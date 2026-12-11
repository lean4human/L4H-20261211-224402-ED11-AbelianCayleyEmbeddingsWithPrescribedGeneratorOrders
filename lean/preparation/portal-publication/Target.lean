import Mathlib

universe u v

def wishpool_target_prop : Prop :=
  ∀ (V : Type u) (I : Type v) [Finite V] [Finite I] [DecidableEq I]
    (G : SimpleGraph V), G.Connected → Nontrivial V →
    ∀ (m : I → ℕ), (∀ i, 2 ≤ m i) →
    let Arc := {p : V × V // G.Adj p.1 p.2}
    let reverse : Arc → Arc := fun a => ⟨(a.1.2, a.1.1), a.2.symm⟩
    ∀ classOf : Arc → I,
      (∀ a, classOf (reverse a) = classOf a) →
      Function.Surjective classOf →
      (∀ (i : I) (u : V),
        (Set.ncard {w : V | ∃ h : G.Adj u w, classOf ⟨(u, w), h⟩ = i}) ≤ 2) →
      ∀ (root : V) (walks : ∀ w, G.Walk root w),
        (∃ (A : Type v) (_ : AddCommGroup A), Finite A ∧
          ∃ g : I → A, ∃ f : G ↪g SimpleGraph.addCayley (Set.range g),
            (∀ i, addOrderOf (g i) = m i) ∧
            (∀ i j, i ≠ j → ¬ (g i = g j ∨ g i = -g j)) ∧
            (∀ a : Arc,
              f a.1.2 - f a.1.1 = g (classOf a) ∨
              f a.1.2 - f a.1.1 = -g (classOf a))) ↔
        ∃ forward : Arc → Bool,
          (∀ a, forward (reverse a) = !(forward a)) ∧
          let P := (i : I) → ZMod (m i)
          let basis : I → P := fun i => Pi.single i 1
          let step : Arc → P := fun a =>
            if forward a then basis (classOf a) else -basis (classOf a)
          ∃ sum : (u w : V) → G.Walk u w → P,
            (∀ u, sum u u .nil = 0) ∧
            (∀ (u v w : V) (h : G.Adj u v) (p : G.Walk v w),
              sum u w (.cons h p) = step ⟨(u, v), h⟩ + sum v w p) ∧
            let x := fun w => sum root w (walks w)
            let relation := fun (a : Arc) => x a.1.2 - x a.1.1 - step a
            let R := AddSubgroup.closure (Set.range relation)
            let q := QuotientAddGroup.mk' R
            let generator := fun i => q (basis i)
            let label := fun w => q (x w)
            (∀ i, addOrderOf (generator i) = m i) ∧
            (∀ i j, i ≠ j → ¬ (generator i = generator j ∨ generator i = -generator j)) ∧
            Function.Injective label ∧
            (∀ u w, u ≠ w → ¬ G.Adj u w → ∀ i,
              ¬ (label w - label u = generator i ∨ label w - label u = -generator i))
