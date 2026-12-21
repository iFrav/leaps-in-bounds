module

public import LeapsInBounds.Proofs.BookRamseyGen.EnvWin
public import LeapsInBounds.Proofs.BookRamseyGen.HintCode
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.Leaves

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Earlier
open LeapsInBounds.Proofs.BookRamseyGen

set_option linter.concreteInstances false

def vals : List ℕ := [13, 12, 11, 10, 9, 8, 7, 6, 5]
def fs : List ℤ := vals.map fN
def ps : List ℤ := vals.map pN
def M : ℤ := 6
def pars : List (ℤ × ℤ × ℤ) := [(1, 0, 8), (1, 0, 12), (1, 0, 16), (0, 1, 16), (0, 0, 1), (0, 0, -1)]
def cov : List ℕ → List ℕ → Bool := fun hv _ => regionCheck vals hv

instance : QSet := ⟨[], rfl⟩

abbrev PendOK : Prop := Regions

theorem hvn : vals.Nodup := by decide
theorem hcov (H : PendOK) : ∀ hv h, cov hv h = true → NoHist vals hv :=
  fun hv _ hc => regionCheck_sound H vals hv hc
theorem hw : histWinW vals fs ps M = true := by decide +kernel

theorem ok (H : PendOK) (dlg : List (ℕ × ℕ)) (hd : ∀ e ∈ dlg, GoodE vals e.1 e.2) (f P E : ℕ) (s : List String)
    (h : forceLLN (decodeHintsL s) (fun hs => forceDl (dlg.map (fun e => (decPre e.1, mkNdM vals (decPre e.1) e.2)))
      (fun dl => forceLN (decPre P) (fun pre => forceRw (mkNdM vals pre E) (fun nd =>
        (envGo pars cov vals dl f pre nd hs).isSome)))) = true) : GoodE vals P E :=
  goodE_of_forceH pars cov vals hvn (hcov H) dlg hd f P E _ h

theorem gc {P E : ℕ} {l : List (ℕ × ℕ)} (h : GoodE vals P E) (t : ∀ e ∈ l, GoodE vals e.1 e.2) :
    ∀ e ∈ (P, E) :: l, GoodE vals e.1 e.2 := goodE_cons vals h t

theorem gn : ∀ e ∈ ([] : List (ℕ × ℕ)), GoodE vals e.1 e.2 := goodE_nil vals

end LeapsInBounds.Proofs.BookRamsey4722.Earlier
