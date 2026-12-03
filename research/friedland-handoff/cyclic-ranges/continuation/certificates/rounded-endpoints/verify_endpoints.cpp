// Reconstruct each full cyclic tangent witness from the orbit exponents and packet counts.
// Build: c++ -O2 -std=c++17 verify_endpoints.cpp -o verify_endpoints
// Run: ./verify_endpoints < certificates.txt
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using V = std::vector<int>;
using Matrix = std::vector<V>;
using Wide = std::int64_t;
int p;

void need(bool predicate, const char* message) {
    if (!predicate) throw std::runtime_error(message);
}
int read() { int x; if (!(std::cin >> x)) throw std::runtime_error("incomplete input"); return x; }
int residue(Wide z) { int t=static_cast<int>(z%p); return t<0?t+p:t; }
int power(int x,int e) {
    int z=1;
    for (;e;e/=2,x=residue(Wide(x)*x)) if (e%2) z=residue(Wide(z)*x);
    return z;
}
Matrix transpose(const Matrix& x) {
    Matrix y(x.at(0).size(),V(x.size()));
    for (std::size_t i=0;i<x.size();++i) for(std::size_t j=0;j<x[i].size();++j) y[j][i]=x[i][j];
    return y;
}
int dot(const V& x,const V& y) {
    need(x.size()==y.size(),"incompatible dot"); Wide z=0;
    for(std::size_t i=0;i<x.size();++i)z+=Wide(x[i])*y[i];
    return residue(z);
}

struct Reduction { int rank, minor; V cols; Matrix kernel; };
Reduction eliminate(Matrix rows,bool kernel) {
    int height=rows.size(), width=rows.at(0).size(), rank=0, det=1;
    V pivots;
    for(int j=0;j<width && rank<height;++j) {
        int k=rank;
        while(k<height && !rows[k][j])++k;
        if(k==height)continue;
        if(k!=rank) {std::swap(rows[k],rows[rank]); det=residue(-det);}
        V& pivot=rows[rank];
        int v=pivot[j];
        det=residue(Wide(det)*v);
        int inv=power(v,p-2);
        for(int c=j;c<width;++c)pivot[c]=residue(Wide(pivot[c])*inv);
        for(int i=rank+1;i<height;++i) {
            V& row=rows[i];int f=row[j];if(!f)continue;
            row[j]=0;
            for(int c=j+1;c<width;++c)row[c]=residue(row[c]-Wide(f)*pivot[c]);
        }
        pivots.push_back(j);++rank;
    }
    Matrix basis;
    if(kernel) {
        std::vector<bool> used(width,false);
        for(int j:pivots)used[j]=true;
        for(int j=0;j<width;++j)if(!used[j]) {
            V v(width);v[j]=1;
            for(int i=rank-1;i>=0;--i) {
                int col=pivots[i];Wide sum=0;
                for(int c=col+1;c<width;++c)sum+=Wide(rows[i][c])*v[c];
                v[col]=residue(-sum);
            }
            basis.push_back(std::move(v));
        }
    }
    return {rank,det,std::move(pivots),std::move(basis)};
}

void verify() {
    int a=read(),b=read(),n=read(),r=read(); p=read();int omega=read();
    need(a==10 && b>=10 && b<100000 && n>0 && r>0 && p<300000,"geometry bounds");
    int S=a+b-2,c=(43*(b+8))/5,D=a*b-r,h=D-S,q=r-n,m=D/h;
    need(h>0 && q>0 && m>0,"normal parameters");
    need(r==(Wide(a)*b*c+S+c-1)/(S+c),"ray dimension count");
    need(n==std::min<Wide>(9*(b-1),Wide(r)*S/D),"highest third side");
    need(Wide(r)*(S+n)>=Wide(a)*b*n && Wide(r-1)*(S+n)<Wide(a)*b*n,"top dimension count");
    for(int i=2;i*i<=p;++i)need(p%i,"prime modulus");
    need(omega>0 && omega<p,"root range");
    V phases(r); phases[0]=1;
    for(int i=1;i<r;++i){phases[i]=residue(Wide(omega)*phases[i-1]);need(phases[i]!=1,"short orbit");}
    need(residue(Wide(omega)*phases.back())==1,"orbit period");
    auto phase=[&](int shift,int colour){return phases[((Wide(shift%r+r)*colour)%r)];};
    V alpha(a),beta(b),gap(b,9);
    for(int& x:alpha){x=read();need(x>=0 && x<r,"alpha range");}
    int exceptions=read();
    for(int j=0;j<exceptions;++j){int index=read(),g=read();need(index>=0&&index<b&&g>0&&gap[index]==9&&g!=9,"gap declaration");gap[index]=g;}
    int last=0;for(int j=0;j<b;++j){beta[j]=last;last+=gap[j];}
    need(last==r,"beta period");
    // One pivot per colour, then one elementary coordinate difference per free cell.
    V first(r,-1),colours;
    Matrix arms(a+b,V(D));
    for(int i=0;i<a;++i)for(int j=0;j<b;++j){
        int c0=(alpha[i]+beta[j])%r, cell=i*b+j;
        if(first[c0]<0){first[c0]=cell;continue;}
        int k=colours.size();need(k<D,"too many free coordinates");colours.push_back(c0);
        int ip=first[c0]/b,jp=first[c0]%b;
        ++arms[i][k];--arms[ip][k];++arms[a+j][k];--arms[a+jp][k];
    }
    need(std::all_of(first.begin(),first.end(),[](int v){return v>=0;})&&int(colours.size())==D,"colour coverage");
    for(auto& row:arms)for(int& z:row)z=residue(z);
    auto identity=eliminate(arms,true);
    need(identity.rank==D-h && int(identity.kernel.size())==h,"identity tangent normal dimension");
    for(auto& v:identity.kernel)for(auto& row:arms)need(dot(row,v)==0,"identity normal relation");
    // Private point orbits followed by short shared blocks, with all weights one.
    Matrix U(h*m,V(D));
    for(int j=0;j<m;++j)for(int l=0;l<h;++l)for(int k=0;k<D;++k)
        U[j*h+l][k]=residue(Wide(phase(-j,colours[k]))*identity.kernel[l][k]);
    auto ordinary=eliminate(U,true);
    int rem=D-h*m;need(ordinary.rank==h*m && int(ordinary.kernel.size())==rem,"ordinary block rank");
    for(auto& v:ordinary.kernel)for(auto& row:U)need(dot(row,v)==0,"ordinary annihilator");
    int shapes=read(),groups=0,points=0,normalRank=0;
    std::cout<<"{\"b\":"<<b<<",\"floorThird\":"<<c<<",\"top\":"<<n<<",\"rank\":"<<r
             <<",\"p\":"<<p<<",\"omega\":"<<omega<<",\"identityRank\":"<<identity.rank
             <<",\"ordinaryRank\":"<<ordinary.rank<<",\"blocks\":[";
    for(int l=0;l<shapes;++l) {
        int u=read(),v=read(),copies=read();need(u>0&&v>=0&&copies>0&&h*v<=u*rem,"packet budget");
        int rank=0,minor=1; V ids;
        if(v){
            Matrix Q(u*rem,V(h*v));
            for(int z=0;z<u;++z)for(int j=0;j<v;++j) {
                const int shift=m*z-u*m-j;
                for(int f=0;f<h;++f) {
                    V full(D);
                    for(int k=0;k<D;++k)full[k]=residue(Wide(phase(shift,colours[k]))*identity.kernel[f][k]);
                    for(int i=0;i<rem;++i)Q[z*rem+i][j*h+f]=dot(ordinary.kernel[i],full);
                }
            }
            const auto schur=eliminate(transpose(Q),false);
            rank=schur.rank;minor=schur.minor;ids=schur.cols;
            need(rank==h*v && minor!=0,"deficient shared minor");
        }
        groups+=copies*u;points+=copies*(u*m+v);normalRank+=copies*(u*ordinary.rank+rank);
        if(l)std::cout<<',';
        std::cout<<"{\"u\":"<<u<<",\"v\":"<<v<<",\"copies\":"<<copies<<",\"minor\":"<<minor
                 <<",\"rows\":"<<u*rem<<",\"columns\":"<<h*v<<",\"selectedRows\":[";
        for(std::size_t i=0;i<ids.size();++i){if(i)std::cout<<',';std::cout<<ids[i];}
        std::cout<<"]}";
    }
    need(groups==q && points==r && normalRank==r*h,"global packet assembly");
    std::cout<<"],\"globalNormalRank\":"<<normalRank<<"}\n";
}

int main(){try {int cases=read();need(cases>0 && cases<100,"case count");for(int i=0;i<cases;++i)verify();
    int extra;need(!(std::cin>>extra),"trailing input");return 0;
} catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
