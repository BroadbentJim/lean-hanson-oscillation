import Main.Order

noncomputable section
namespace Hanson.Logic
universe u v w
structure SortSpace where
  carrier : Type u
  metric : MetricSpace carrier
  complete : @CompleteSpace carrier metric.toUniformSpace
  inhabited : Nonempty carrier
  bounded : @Bornology.IsBounded carrier metric.toBornology Set.univ

attribute [instance] SortSpace.metric SortSpace.complete SortSpace.inhabited

inductive Ctx (S : Type v)
  | empty
  | atom (s : S)
  | pair (a b : Ctx S)

variable {S : Type v}
def Env (D : S → SortSpace.{u}) : Ctx S → Type u
  | .empty => PUnit
  | .atom s => (D s).carrier
  | .pair a b => Env D a × Env D b

instance envMetric (D : S → SortSpace) (a : Ctx S) : MetricSpace (Env D a) :=
  match a with
  | .empty => inferInstanceAs (MetricSpace PUnit)
  | .atom s => (D s).metric
  | .pair b c =>
    let : MetricSpace (Env D b) := envMetric D b
    let : MetricSpace (Env D c) := envMetric D c
    inferInstanceAs (MetricSpace (Env D b × Env D c))

structure Lang (S : Type v) where
  func : Ctx S → S → Type w
  pred : Ctx S → Type w

variable {L : Lang.{v,w} S}

structure Model (L : Lang.{v,w} S) where
  D : S → SortSpace.{u}
  fn : ∀ {a s}, L.func a s → Env D a → (D s).carrier
  rel : ∀ {a}, L.pred a → Env D a → Value
  fnUC : ∀ {a s} (f : L.func a s), UniformContinuous (fn f)
  relUC : ∀ {a} (p : L.pred a), UniformContinuous (rel p)

inductive Term (L : Lang.{v,w} S) : Ctx S → Ctx S → Type (max v w)
  | id {a} : Term L a a
  | nil {a} : Term L a .empty
  | fst {a b} : Term L (.pair a b) a
  | snd {a b} : Term L (.pair a b) b
  | pair {a b c} : Term L a b → Term L a c → Term L a (.pair b c)
  | comp {a b c} : Term L b c → Term L a b → Term L a c
  | app {a s} : L.func a s → Term L a (.atom s)

section
variable {a b : Ctx S}
def Term.eval (M : Model L) : {a b : Ctx S} → Term L a b → Env M.D a → Env M.D b
  | _, _, .id => fun x => x
  | _, _, .nil => fun _ => PUnit.unit
  | _, _, .fst => fun x => x.1
  | _, _, .snd => fun x => x.2
  | _, _, .pair f g => fun x => (f.eval M x,g.eval M x)
  | _, _, .comp f g => fun x => f.eval M (g.eval M x)
  | _, _, .app f => M.fn f

theorem Term.uc (M : Model L) (t : Term L a b) : UniformContinuous (t.eval M) := by
  induction t with
  | id => exact uniformContinuous_id
  | nil => exact uniformContinuous_const
  | fst => exact uniformContinuous_fst
  | snd => exact uniformContinuous_snd
  | pair f g ih jh => exact ih.prodMk jh
  | comp f g ih jh => exact ih.comp jh
  | app f => exact M.fnUC f

end
inductive Formula (L : Lang.{v,w} S) : Ctx S → Type (max v w)
  | rel {a} : L.pred a → Formula L a
  | sub {a b} : Formula L b → Term L a b → Formula L a
  | conn {a} (n : ℕ) (f : (Fin n → Value) → Value) (hc : Continuous f)
      (p : Fin n → Formula L a) : Formula L a
  | sup {a} (s : S) : Formula L (.pair a (.atom s)) → Formula L a
  | inf {a} (s : S) : Formula L (.pair a (.atom s)) → Formula L a

def Formula.eval (M : Model L) : {a : Ctx S} → Formula L a → Env M.D a → Value
  | _, .rel p => M.rel p
  | _, .sub p t => fun x => p.eval M (t.eval M x)
  | _, .conn _ f _ p => fun x => f fun i => (p i).eval M x
  | _, .sup s p => fun x => ⨆ y : (M.D s).carrier, p.eval M (x,y)
  | _, .inf s p => fun x => ⨅ y : (M.D s).carrier, p.eval M (x,y)

end Hanson.Logic
