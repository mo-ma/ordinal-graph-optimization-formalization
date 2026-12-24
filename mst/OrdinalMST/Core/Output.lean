import OrdinalMST.Core.Enumeration
import OrdinalMST.Core.Rank
import OrdinalMST.Core.Optimum

/-! # One scan chosen from the ranking profile -/
noncomputable section
namespace OrdinalMST.Profile
open scoped Classical
variable {V : Type*} [Fintype V] (p : Profile V)

/-- Choose an orientation of each pair once, independently of distances. -/
def order : List (V × V) :=
  Classical.choose (enumerate_pairs p.rank p.rank_symm p.rank_distinct)

/-- Run Kruskal on the common order. This definition has no metric
parameter. Earlier rejected pairs do not affect the acceptance test
by accepted_iff_not_forestConnected. -/
def output : List (V × V) :=
  p.order.filter fun e => decide (Accepted p.rank e.1 e.2)


end OrdinalMST.Profile
end
