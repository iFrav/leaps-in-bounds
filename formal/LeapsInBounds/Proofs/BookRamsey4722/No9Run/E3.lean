module

public import LeapsInBounds.Proofs.BookRamsey4722.No9Run.R3_0
public import LeapsInBounds.Proofs.BookRamsey4722.No9TaskSound

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9B.N3

theorem len : (recT 0 recsQ3).length = 22 := by decide +kernel

set_option maxRecDepth 100000 in

theorem dead : ∀ R ∈ recsQ3, deadB qQ3 R.L = true :=
  No9.upto_dead qQ3 recsQ3 22 len ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, trivial⟩

end LeapsInBounds.Proofs.BookRamsey4722.No9B.N3
