// Verify a batch of cyclic tensor-rank certificates using the physical
// tangent equations and full packet matrices. Input format: see certificates.txt.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Row = std::vector<int>;
using Matrix = std::vector<Row>;
using I64 = std::int64_t;
void require(bool truth, const char* message) {
    if (!truth) throw std::runtime_error(message);
}

class Field {
public:
    explicit Field(int modulus) : p(modulus) {
        require(p>=2, "invalid field size");
        for (int j=2; I64(j)*j<=p; ++j) require(p%j!=0, "composite field size");
    }
    int mod(I64 x) const {
        const int v=static_cast<int>(x%p);
        return v<0 ? v+p : v;
    }
    int inv(int x) const {
        require(x!=0, "zero pivot");
        int out=1;
        for (int k=p-2;k>0;k/=2) {
            if (k%2) out=mod(I64(out)*x);
            x=mod(I64(x)*x);
        }
        return out;
    }
    int p;
};

struct Result {
    Row pivot_columns;
    int product=1;
};
Result eliminate(Matrix& rows, const Field& f, bool reduced) {
    const int n=static_cast<int>(rows.size()), m=static_cast<int>(rows.at(0).size());
    Result out;
    for (int col=0;col<m;++col) {
        const int k=static_cast<int>(out.pivot_columns.size());
        if (k==n) break;
        int i=k;
        while (i<n && rows[i][col]==0) ++i;
        if (i==n) continue;
        if (k!=i) {
            rows[k].swap(rows[i]);
            out.product=f.mod(-out.product);
        }
        out.product=f.mod(I64(out.product)*rows[k][col]);
        const int divisor=f.inv(rows[k][col]);
        for (int j=col;j<m;++j) rows[k][j]=f.mod(I64(rows[k][j])*divisor);
        for (int target=reduced?0:k+1;target<n;++target) {
            const int mult=rows[target][col];
            if (target==k || !mult) continue;
            rows[target][col]=0;
            for (int j=col+1;j<m;++j)
                rows[target][j]=f.mod(rows[target][j]-I64(mult)*rows[k][j]);
        }
        out.pivot_columns.push_back(col);
    }
    return out;
}

struct Cell { int i, j, i0, j0, color; };
struct Packet { int groups, extra, copies; };
struct Case {
    int a=0,b=0,c=0,r=0,p=0,root=0;
    Row alpha,beta;
    std::vector<Packet> packets;
};
Case read_case(std::istream& in) {
    Case work;
    in>>work.a>>work.b>>work.c>>work.r>>work.p>>work.root;
    require(in.good() && work.a>=3 && work.b>=work.a && work.c>=work.b && work.r>=work.c,
            "invalid dimensions");
    work.alpha.resize(work.a);
    for (auto& value:work.alpha) {
        in>>value;
        require(in.good() && value>=0 && value<work.r,"invalid exponent");
    }
    Row gaps(work.b,work.a-1);
    int changes;
    in>>changes;
    require(changes>=0 && changes<=work.b,"invalid number of gaps");
    int previous=-1;
    for (int i=0;i<changes;++i) {
        int pos,value; in>>pos>>value;
        require(in.good() && pos>previous && pos<work.b && value>0,"invalid gap");
        gaps[pos]=value;
        previous=pos;
    }
    int exponent=0;
    for (int step:gaps) {
        work.beta.push_back(exponent);
        exponent+=step;
    }
    require(exponent==work.r,"cyclic gap sum");
    int types; in>>types;
    require(types>=1 && types<=work.r,"packet count");
    for (int i=0;i<types;++i) {
        Packet t{}; in>>t.groups>>t.extra>>t.copies;
        require(!in.fail() && t.groups>0 && t.extra>=0 && t.copies>0,"packet parameters");
        work.packets.push_back(t);
    }
    return work;
}

void check(const Case& w) {
    const Field field(w.p);
    const int a=w.a,b=w.b,c=w.c,r=w.r;
    const int D=a*b-r,H=D-(a+b-2),m=H>0?D/H:0;
    const int q=r-c;
    const I64 volume=I64(a)*b*c;
    require(H>0 && m>0 && q>0 && I64(r-1)*(a+b+c-2)<volume &&
            volume<=I64(r)*(a+b+c-2),"parameter count");
    Row roots(r);
    std::vector<bool> used(w.p);
    int z=1;
    for (int i=0;i<r;++i) {
        require(z && !used[z],"root order");
        roots[i]=z; used[z]=true;
        z=field.mod(I64(z)*w.root);
    }
    require(z==1,"root period");
    Row first(r,-1);
    std::vector<Cell> free;
    for (int i=0;i<a;++i) for (int j=0;j<b;++j) {
        int color=(w.alpha[i]+w.beta[j])%r;
        if (first[color]==-1) first[color]=i*b+j;
        else free.push_back({i,j,first[color]/b,first[color]%b,color});
    }
    require(std::find(first.begin(),first.end(),-1)==first.end() &&
            static_cast<int>(free.size())==D,"color coverage");
    Matrix arms(a+b,Row(D));
    for (int d=0;d<D;++d) {
        Cell v=free[d];
        ++arms[v.i][d]; --arms[v.i0][d]; ++arms[a+v.j][d]; --arms[a+v.j0][d];
    }
    for (auto& row:arms) for (auto& v:row) v=field.mod(v);
    const Row pivots=eliminate(arms,field,true).pivot_columns;
    require(static_cast<int>(pivots.size())==a+b-2,"arm dimension");
    Matrix normal(D,Row(H));
    int index=0;
    for (int d=0;d<D;++d) {
        if (std::binary_search(pivots.begin(),pivots.end(),d)) continue;
        require(index<H,"too many generators");
        normal[d][index]=1;
        for (int i=0;i<a+b-2;++i) normal[pivots[i]][index]=field.mod(-arms[i][d]);
        ++index;
    }
    require(index==H,"normal dimension");
    // Confirm the original, unscaled arm contractions at *every* mark. The
    // compensating cell lies in the same color as the free cell.
    Matrix arm_values(a+b,Row(H));
    Row x(a),y(b);
    for (int t=0;t<r;++t) {
        for (auto& row:arm_values) std::fill(row.begin(),row.end(),0);
        for (int i=0;i<a;++i) x[i]=roots[I64(t)*w.alpha[i]%r];
        for (int j=0;j<b;++j) y[j]=roots[I64(t)*w.beta[j]%r];
        for (int d=0;d<D;++d) {
            const Cell v=free[d];
            const int pos=I64(t)*v.color%r;
            require(field.mod(I64(x[v.i])*y[v.j])==roots[pos] &&
                    field.mod(I64(x[v.i0])*y[v.j0])==roots[pos],"point coordinates");
            for (int l=0;l<H;++l) {
                if (!normal[d][l]) continue;
                const int u=field.mod(I64(normal[d][l])*roots[(r-pos)%r]);
                auto add=[&](int row, I64 diff) {
                    arm_values[row][l]=field.mod(arm_values[row][l]+diff);
                };
                add(v.i,I64(u)*y[v.j]); add(v.i0,-I64(u)*y[v.j0]);
                add(a+v.j,I64(u)*x[v.i]); add(a+v.j0,-I64(u)*x[v.i0]);
            }
        }
        for (const auto& row:arm_values)
            require(std::all_of(row.begin(),row.end(),[](int el){return el==0;}),"normal check");
    }
    int points=0,relations=0;
    std::cout<<b<<" "<<c<<" "<<r<<" "<<field.p<<" "<<H<<" ";
    for (const Packet packet:w.packets) {
        const int k=packet.groups;
        const int amount=k*m+packet.extra, cols=H*amount;
        require(amount<=r && cols<=k*D,"template size");
        Matrix coupled(k*D,Row(cols));
        for (int t=0;t<amount;++t) {
            for (int d=0;d<D;++d) {
                const int char_idx=I64(t)*free[d].color%r;
                for (int l=0;l<H;++l) {
                    const int v=field.mod(I64(roots[(r-char_idx)%r])*normal[d][l]);
                    if (t<k*m) coupled[(t/m)*D+d][t*H+l]=v;
                    else for (int g=0;g<k;++g) coupled[g*D+d][t*H+l]=v;
                }
            }
        }
        const auto result=eliminate(coupled,field,false);
        require(static_cast<int>(result.pivot_columns.size())==cols && result.product!=0,"packet rank");
        std::cout<<k<<"x"<<packet.extra<<"="<<result.product<<" ";
        points+=amount*packet.copies; relations+=k*packet.copies;
    }
    require(points==r && relations==q,"packet assembly");
    std::cout<<"whole="<<I64(H)*r<<"/"<<I64(q)*D<<"\n";
}
} // namespace

int main(int argc,char** argv) {
    try {
        require(argc==2,"usage: verify_direct_batch CERTIFICATES");
        std::ifstream in(argv[1]);
        int cases; in>>cases;
        require(in.good() && cases>0,"missing certificate file");
        for (int k=0;k<cases;++k) check(read_case(in));
        std::string remainder;
        require(!(in>>remainder),"unexpected trailing input");
        return 0;
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<"\n";
        return 1;
    }
}
