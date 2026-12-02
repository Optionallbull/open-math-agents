import Lean

set_option autoImplicit false

namespace Erdos151

def cycleEdge (a b : Nat) : Prop :=
  (a + 1) % 5 = b ∨ (b + 1) % 5 = a

theorem cycleEdge_symm {a b : Nat} : cycleEdge a b → cycleEdge b a := by
  intro h
  exact h.symm

theorem palette_triangle (a b c : Nat)
    (ha : a < 5) (hb : b < 5) (hc : c < 5)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (cycleEdge a b ∨ cycleEdge b c ∨ cycleEdge c a) ∧
      ¬ (cycleEdge a b ∧ cycleEdge b c ∧ cycleEdge c a) := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hc' with rfl | rfl | rfl | rfl | rfl <;> simp_all [cycleEdge]

def InTriangle {V : Type} (g : V → V → Prop) (x y : V) : Prop :=
  ∃ z, g y z ∧ g z x

/-- The five-color condition is imposed only on edges that belong to triangles. -/
theorem hitting_subgraph {V : Type} (g : V → V → Prop) (label : V → Nat)
    (hs : ∀ {x y}, g x y → g y x)
    (hb : ∀ x, label x < 5)
    (hp : ∀ {x y}, g x y → InTriangle g x y → label x ≠ label y) :
    ∃ f : V → V → Prop,
      (∀ x y, f x y → g x y) ∧
      (∀ x y, f x y → f y x) ∧
      (∀ x y z, ¬ (f x y ∧ f y z ∧ f z x)) ∧
      (∀ x y, g x y → ¬ InTriangle g x y → f x y) ∧
      (∀ x y z, g x y → g y z → g z x → f x y ∨ f y z ∨ f z x) := by
  let f (x y : V) :=
    g x y ∧ (¬ InTriangle g x y ∨ cycleEdge (label x) (label y))
  have color (x y z : V) (hxy : g x y) (hyz : g y z) (hzx : g z x) :=
    palette_triangle (label x) (label y) (label z) (hb x) (hb y) (hb z)
      (hp hxy ⟨z, hyz, hzx⟩) (hp hyz ⟨x, hzx, hxy⟩) (hp hzx ⟨y, hxy, hyz⟩)
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact hxy.1
  · intro x y hxy
    refine ⟨hs hxy.1, ?_⟩
    rcases hxy.2 with hout | hred
    · left
      rintro ⟨z, hxz, hzy⟩
      exact hout ⟨z, hs hzy, hs hxz⟩
    · exact Or.inr (cycleEdge_symm hred)
  · rintro x y z ⟨hxy, hyz, hzx⟩
    exact (color x y z hxy.1 hyz.1 hzx.1).2
      ⟨hxy.2.resolve_left (fun h => h ⟨z, hyz.1, hzx.1⟩),
       hyz.2.resolve_left (fun h => h ⟨x, hzx.1, hxy.1⟩),
       hzx.2.resolve_left (fun h => h ⟨y, hxy.1, hyz.1⟩)⟩
  · intro x y hxy hout
    exact ⟨hxy, Or.inl hout⟩
  · intro x y z hxy hyz hzx
    rcases (color x y z hxy hyz hzx).1 with red | red | red
    · exact Or.inl ⟨hxy, Or.inr red⟩
    · exact Or.inr (Or.inl ⟨hyz, Or.inr red⟩)
    · exact Or.inr (Or.inr ⟨hzx, Or.inr red⟩)

end Erdos151
