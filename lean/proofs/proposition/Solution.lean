-- trureturing-ref: cb354af3c0bdba97a139f30182b615ce4fb3a153
import Target
import D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaPrescribedOrders

open D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaPrescribedOrders
  (EdgeClasses Orientation Passes arcStep walkSum result)

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  intro V I finiteV finiteI decI G hConnected hNontrivial m hm
    classOf hReverse hOnto hDegree root walks
  let C : EdgeClasses G I := ⟨classOf, hReverse, hOnto⟩
  have criterion := result C m hm hConnected root walks
  constructor
  · rintro ⟨A, groupA, finiteA, g, embed, hOrder, hDistinct, hEdge⟩
    obtain ⟨o, passes⟩ := criterion.mp
      ⟨A, groupA, finiteA, ⟨{
        generator := g
        embedding := embed
        order := hOrder
        distinct := fun {i j} hij => hDistinct i j hij
        edge := hEdge }⟩⟩
    refine ⟨o.forward, o.reverse_forward, (fun _ _ p => walkSum (m := m) C o p),
      ?_, ?_, passes.order, ?_, passes.injective, ?_⟩
    · intro u
      change walkSum (m := m) C o (.nil : G.Walk u u) = 0
      unfold walkSum <;> rfl
    · intro u v w h p
      change walkSum (m := m) C o (.cons h p) =
        arcStep (m := m) C o ⟨(u, v), h⟩ + walkSum (m := m) C o p
      conv =>
        lhs
        unfold walkSum
      all_goals rfl
    · exact fun i j hij => passes.distinct hij
    · exact fun u w huw hn i => passes.nonedge huw hn i
  · rintro ⟨forward, hForward, sum, hNil, hCons, hOrder, hDistinct, hInjective, hNonedge⟩
    let o : Orientation G := ⟨forward, hForward⟩
    have hSum : sum = fun _ _ p => walkSum (m := m) C o p := by
      funext u w p
      change sum u w p = walkSum (m := m) C o p
      induction p with
      | nil =>
        unfold walkSum
        exact hNil _
      | @cons u v w h p ih =>
        rw [hCons u v w h p]
        conv =>
          rhs
          unfold walkSum
        exact congrArg (fun tail => arcStep (m := m) C o ⟨(u, v), h⟩ + tail) ih
    subst sum
    have passes : Passes (m := m) C o walks := {
      order := hOrder
      distinct := fun {i j} hij => hDistinct i j hij
      injective := hInjective
      nonedge := fun {u w} huw hn i => hNonedge u w huw hn i }
    obtain ⟨A, groupA, finiteA, ⟨r⟩⟩ := criterion.mpr ⟨o, passes⟩
    exact ⟨A, groupA, finiteA, r.generator, r.embedding, r.order,
      (fun i j hij => r.distinct hij), (fun a => r.edge a)⟩
