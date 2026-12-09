import Friedland464
import Friedland475
import Friedland507
import Friedland510
import Friedland511

/-! Joint import of five independently verified, namespace-isolated Friedland endpoints. -/

namespace FriedlandFiveCertified

theorem ranks :
    Arxiv.«0805.3777».IsGenericRank [10,464,4062] 4157 ∧
    Arxiv.«0805.3777».IsGenericRank [10,475,4161] 4256 ∧
    Arxiv.«0805.3777».IsGenericRank [10,507,4430] 4542 ∧
    Arxiv.«0805.3777».IsGenericRank [10,510,4457] 4569 ∧
    Arxiv.«0805.3777».IsGenericRank [10,511,4466] 4578 :=
  ⟨Friedland464.rank,Friedland475.rank,Friedland507.rank,Friedland510.rank,Friedland511.rank⟩

end FriedlandFiveCertified
