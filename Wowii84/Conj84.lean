import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# WOWII Conjecture 84

For a connected graph `G` with minimum degree `δ(G) > 0`, `tree(G) ≥ 2 rad(G) / δ(G)`.

* `δ(G) ≥ 2`: a diametral geodesic is an induced tree on `diam(G) + 1 > rad(G)` vertices.
* `δ(G) = 1`: a graph with a leaf `ℓ` and radius `r ≥ 2` has an induced tree on `2r` vertices.
  This follows the argument of github.com/google-deepmind/formal-conjectures/pull/8494:
  take a smallest connected `K ∋ ℓ` of radius `≥ r`; Fajtlowicz's argument (`closure`) shows that
  every vertex of `K` with two neighbours in `K` is a cut vertex. Remove the leaves of `K`
  (`strip_radGe`), apply Lemma Q, and give every vertex of `Z` a private neighbour (`extend`).

Subsets `S` of the vertices are handled through `R G S`, the graph `G` with only the edges inside
`S`, so that Mathlib's walks and distances apply.
-/

namespace Conj84

open SimpleGraph Finset

variable {α : Type*}

section Sets

variable {G : SimpleGraph α}

/-- `G` with only the edges inside `S`. -/
def R (G : SimpleGraph α) (S : Finset α) : SimpleGraph α where
  Adj a b := G.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

@[simp] lemma R_adj {S : Finset α} {a b : α} : (R G S).Adj a b ↔ G.Adj a b ∧ a ∈ S ∧ b ∈ S :=
  Iff.rfl

lemma R_mono {S T : Finset α} (h : S ⊆ T) : R G S ≤ R G T :=
  fun _ _ hab => ⟨hab.1, h hab.2.1, h hab.2.2⟩

/-- `S` induces a connected subgraph. -/
def Conn (G : SimpleGraph α) (S : Finset α) : Prop := ∀ a ∈ S, ∀ b ∈ S, (R G S).Reachable a b

/-- `S` is nonempty and connected, and every vertex of `S` has eccentricity at least `r` in it. -/
def RadGe (G : SimpleGraph α) (S : Finset α) (r : ℕ) : Prop :=
  S.Nonempty ∧ Conn G S ∧ ∀ a ∈ S, ∃ b ∈ S, r ≤ (R G S).dist a b

/-- `x` has two distinct neighbours in `S`. -/
def Two (G : SimpleGraph α) (S : Finset α) (x : α) : Prop :=
  ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ G.Adj x u ∧ G.Adj x w

lemma supp_mem {S : Finset α} {a b : α} (p : (R G S).Walk a b) (ha : a ∈ S) :
    ∀ v ∈ p.support, v ∈ S := by
  induction p with
  | nil => simpa using ha
  | cons h q ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ha
    · exact ih h.2.2 v hv

/-- A walk of `R G S` whose vertices lie in `T` is a walk of `R G T`. -/
lemma lift {S T : Finset α} {a b : α} (p : (R G S).Walk a b) (hp : ∀ v ∈ p.support, v ∈ T) :
    ∃ q : (R G T).Walk a b, q.length = p.length := by
  refine ⟨p.transfer (R G T) fun e he => ?_, p.length_transfer _⟩
  induction e using Sym2.ind with
  | h u v =>
    rw [mem_edgeSet]
    exact ⟨(p.adj_of_mem_edges he).1, hp u (p.fst_mem_support_of_mem_edges he),
      hp v (p.snd_mem_support_of_mem_edges he)⟩

lemma dist_mono {S T : Finset α} (h : S ⊆ T) {a b : α} (hr : (R G S).Reachable a b) :
    (R G T).dist a b ≤ (R G S).dist a b := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  calc (R G T).dist a b ≤ (p.mapLe (R_mono h)).length := dist_le _
    _ = _ := by rw [Walk.length_mapLe, hp]

lemma dist_getVert {H : SimpleGraph α} {a b : α} (p : H.Walk a b) (hp : p.length = H.dist a b)
    {i : ℕ} (hi : i ≤ p.length) : H.dist a (p.getVert i) = i := by
  have := length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
  rw [Walk.take_length, inf_eq_left.mpr hi] at this
  exact this.symm

lemma conn_of_hub {S : Finset α} {c : α} (h : ∀ v ∈ S, (R G S).Reachable c v) : Conn G S :=
  fun a ha b hb => (h a ha).symm.trans (h b hb)

/-- An inner vertex of a geodesic has two neighbours. -/
lemma two_of_internal {S : Finset α} {a b : α} (p : (R G S).Walk a b)
    (hp : p.length = (R G S).dist a b) {i : ℕ} (h0 : 0 < i) (hi : i < p.length) :
    Two G S (p.getVert i) := by
  have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
  have h2 := p.adj_getVert_succ hi
  rw [Nat.sub_add_cancel h0] at h1
  refine ⟨_, h1.2.1, _, h2.2.2, fun h => ?_, h1.1.symm, h2.1⟩
  have := (p.isPath_of_length_eq_dist hp).getVert_injOn (show i - 1 ≤ p.length by omega)
    (show i + 1 ≤ p.length by omega) h
  omega

/-- A subset of a connected `J` containing every vertex with two neighbours is connected. -/
lemma conn_sub {J S : Finset α} (hJ : Conn G J) (hSJ : S ⊆ J)
    (h : ∀ v ∈ J, Two G J v → v ∈ S) : Conn G S := by
  intro a ha b hb
  obtain ⟨p, hp⟩ := (hJ a (hSJ ha) b (hSJ hb)).exists_walk_length_eq_dist
  obtain ⟨q, -⟩ := lift (T := S) p fun v hv => by
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hv
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · simpa using ha
    rcases hi.lt_or_eq with hi | rfl
    · exact h _ (supp_mem p (hSJ ha) _ (p.getVert_mem_support i)) (two_of_internal p hp h0 hi)
    · simpa using hb
  exact q.reachable

open Classical in
/-- The vertices of `K` with two neighbours in `K`. -/
noncomputable def strip (G : SimpleGraph α) (K : Finset α) : Finset α := K.filter (Two G K)

open Classical in
lemma mem_strip {K : Finset α} {x : α} : x ∈ strip G K ↔ x ∈ K ∧ Two G K x := by
  unfold strip; exact mem_filter

/-- Removing the leaves lowers the radius by at most one. -/
lemma strip_radGe {K : Finset α} {q : ℕ} (hq : 1 ≤ q) (hK : RadGe G K (q + 1)) :
    RadGe G (strip G K) q := by
  have hsub : strip G K ⊆ K := fun x hx => (mem_strip.1 hx).1
  have hconn := conn_sub hK.2.1 hsub fun v hv hv2 => mem_strip.2 ⟨hv, hv2⟩
  have hfar : ∀ a ∈ K, ∃ w ∈ strip G K, (R G K).dist a w = q := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := hK.2.2 a ha
    obtain ⟨p, hp⟩ := (hK.2.1 a ha b hb).exists_walk_length_eq_dist
    refine ⟨_, mem_strip.2 ⟨supp_mem p ha _ (p.getVert_mem_support q), ?_⟩,
      dist_getVert p hp (by omega)⟩
    exact two_of_internal p hp (by omega) (by omega)
  obtain ⟨a, ha⟩ := hK.1
  obtain ⟨w, hw, -⟩ := hfar a ha
  refine ⟨⟨w, hw⟩, hconn, fun a ha => ?_⟩
  obtain ⟨w, hw, hd⟩ := hfar a (hsub ha)
  exact ⟨w, hw, by rw [← hd]; exact dist_mono hsub (hconn a ha w hw)⟩

/-- A property that passes along the edges of `K` passes along walks in `K`. -/
lemma propagate {K : Finset α} (P : α → Prop) (step : ∀ a ∈ K, ∀ b ∈ K, P a → G.Adj a b → P b) :
    ∀ {x z : α} (_ : (R G K).Walk x z), x ∈ K → P x → P z
  | _, _, .nil, _, h => h
  | _, _, .cons h q, hx, hP => propagate P step q h.2.2 (step _ hx _ h.2.2 hP h.1)

/-- A walk to `z` from a vertex with property `F` leaves the region `F` at a neighbour of `z`. -/
lemma walk_exit {K : Finset α} (F : α → Prop) {z : α} (hz : ¬ F z)
    (hF : ∀ v w, F v → w ∈ K → w ≠ z → G.Adj v w → F w) :
    ∀ {v : α} (_ : (R G K).Walk v z), F v → ∃ w, G.Adj z w ∧ F w
  | _, .nil, h => absurd h hz
  | v, @Walk.cons _ _ _ v1 _ h q, hv => by
    by_cases h1 : v1 = z
    · exact ⟨v, by rw [← h1]; exact h.1.symm, hv⟩
    · exact walk_exit F hz hF q (hF v v1 hv h.2.2 h1 h.1)

lemma tree_single (a : α) : (G.induce (({a} : Finset α) : Set α)).IsTree := by
  rw [coe_singleton]
  exact IsTree.of_subsingleton

lemma induce_R {S T : Finset α} (h : T ⊆ S) :
    (R G S).induce (T : Set α) = G.induce (T : Set α) := by
  ext u v
  simp only [comap_adj, Function.Embedding.coe_subtype, R_adj]
  exact ⟨fun huv => huv.1, fun huv => ⟨huv, h (mem_coe.1 u.2), h (mem_coe.1 v.2)⟩⟩

variable [DecidableEq α]

lemma conn_insert {S : Finset α} {v s : α} (hS : Conn G S) (hs : s ∈ S) (hvs : G.Adj v s) :
    Conn G (insert v S) := by
  refine conn_of_hub (c := s) fun a ha => ?_
  rcases mem_insert.mp ha with rfl | ha
  · exact (Adj.reachable (G := R G _) ⟨hvs, mem_insert_self _ _, mem_insert_of_mem hs⟩).symm
  · exact Reachable.mono (R_mono (subset_insert _ _)) (hS s hs a ha)

/-- Fajtlowicz's argument: if `K - x` is connected with smaller radius and `x` has two
neighbours, then every neighbour `y` of `x` has the same two properties. -/
lemma closure {K : Finset α} {r : ℕ} (hr : 2 ≤ r) (hK : RadGe G K r) {x y : α} (hx : x ∈ K)
    (hxc : Conn G (K.erase x)) (hx2 : Two G K x) (hcrit : ¬ RadGe G (K.erase x) r)
    (hy : y ∈ K) (hxy : G.Adj x y) : Conn G (K.erase y) ∧ Two G K y := by
  obtain ⟨u, hu, w, hw, huw, hxu, hxw⟩ := hx2
  obtain ⟨c, hc, hcr⟩ : ∃ c ∈ K.erase x, ∀ b ∈ K.erase x, (R G (K.erase x)).dist c b < r := by
    by_contra! h
    exact hcrit ⟨⟨u, mem_erase.2 ⟨hxu.ne', hu⟩⟩, hxc, h⟩
  have hcK : c ∈ K := mem_of_mem_erase hc
  have hle : ∀ b ∈ K, b ≠ x → (R G K).dist c b ≤ r - 1 := fun b hb hbx => by
    have hb' := mem_erase.2 ⟨hbx, hb⟩
    have := dist_mono (erase_subset x K) (hxc c hc b hb')
    have := hcr b hb'
    omega
  have hcx : r ≤ (R G K).dist c x := by
    obtain ⟨b, hb, hcb⟩ := hK.2.2 c hcK
    by_cases hbx : b = x
    · exact hbx ▸ hcb
    · have := hle b hb hbx; omega
  have hyx : (R G K).Adj y x := ⟨hxy.symm, hy, hx⟩
  have hcy : (R G K).dist c y = r - 1 := by
    have h1 := hle y hy hxy.ne'
    have h2 := hyx.reachable.dist_triangle_right c
    have h3 : (R G K).dist y x ≤ 1 := by simpa using dist_le (Walk.cons hyx Walk.nil)
    omega
  have hreach : ∀ v ∈ K, v ≠ x → v ≠ y → (R G (K.erase y)).Reachable c v := by
    intro v hv hvx hvy
    have hv' := mem_erase.2 ⟨hvx, hv⟩
    obtain ⟨p, hp⟩ := (hxc c hc v hv').exists_walk_length_eq_dist
    obtain ⟨q, -⟩ := lift (T := K.erase y) p fun z hz => by
      refine mem_erase.2 ⟨fun hzy => ?_, mem_of_mem_erase (supp_mem p hc z hz)⟩
      rw [hzy] at hz
      obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.1 hz
      have h1 := dist_getVert p hp hil
      rw [hi] at h1
      have h2 := dist_mono (erase_subset x K) (hxc c hc y (mem_erase.2 ⟨hxy.ne', hy⟩))
      have h3 : i ≠ p.length := by
        rintro rfl
        exact hvy (p.getVert_length.symm.trans hi)
      have := hcr v hv'
      omega
    exact q.reachable
  refine ⟨conn_of_hub (c := c) fun v hv => ?_, ?_⟩
  · obtain ⟨hvy, hvK⟩ := mem_erase.1 hv
    by_cases hvx : v = x
    · obtain ⟨t, ht, hty, hxt⟩ : ∃ t ∈ K, t ≠ y ∧ G.Adj x t := by
        by_cases h : u = y
        · exact ⟨w, hw, fun hwy => huw (h.trans hwy.symm), hxw⟩
        · exact ⟨u, hu, h, hxu⟩
      rw [hvx]
      exact (hreach t ht hxt.ne' hty).trans
        (Adj.reachable (G := R G _) ⟨hxt.symm, mem_erase.2 ⟨hty, ht⟩, mem_erase.2 ⟨hxy.ne, hx⟩⟩)
    · exact hreach v hvK hvx hvy
  · obtain ⟨p, hp⟩ := (hK.2.1 c hcK y hy).exists_walk_length_eq_dist
    have hlen : p.length = r - 1 := hp.trans hcy
    have hpen := p.adj_getVert_succ (i := r - 2) (by omega)
    rw [show r - 2 + 1 = p.length by omega, Walk.getVert_length] at hpen
    have hd := dist_getVert p hp (i := r - 2) (by omega)
    refine ⟨x, hx, _, hpen.2.1, fun h => ?_, hxy.symm, hpen.1.symm⟩
    rw [← h] at hd
    omega

/-- Lemma Q at level `q`. -/
def Q (G : SimpleGraph α) (q : ℕ) : Prop := ∀ H : Finset α, RadGe G H q →
  ∃ J T Z : Finset α, J ⊆ H ∧ Conn G J ∧ T ⊆ J ∧ (G.induce (T : Set α)).IsTree ∧ Z ⊆ T ∧
    2 ≤ Z.card ∧ 2 * q + 2 ≤ T.card + Z.card ∧ ∀ z ∈ Z, Conn G (J.erase z)

/-- Private neighbours: if every vertex of `K` with two neighbours is a cut vertex, the tree `T`
grows by one new vertex for each `z ∈ Z`. -/
lemma extend {K J T Z : Finset α} (hK : Conn G K) (hcut : ∀ x ∈ K, Two G K x → ¬ Conn G (K.erase x))
    (hJK : J ⊆ K) (hJ2 : ∀ x ∈ J, Two G K x) (hJ : Conn G J) (hTJ : T ⊆ J)
    (hT : (G.induce (T : Set α)).IsTree) (hZT : Z ⊆ T) (hZ2 : 2 ≤ Z.card)
    (hZc : ∀ z ∈ Z, Conn G (J.erase z)) :
    ∃ P ⊆ K, Disjoint J P ∧ P.card = Z.card ∧ (G.induce ((T ∪ P : Finset α) : Set α)).IsTree ∧
      Conn G (J ∪ P) ∧ ∀ p ∈ P, Conn G ((J ∪ P).erase p) := by
  -- `Far z v`: `v` lies in a component of `K - z` that misses `J - z`
  let Far (z v : α) : Prop := v ∈ K.erase z ∧ ∀ u ∈ J.erase z, ¬ (R G (K.erase z)).Reachable u v
  have hfar : ∀ z ∈ Z, ∃ w, G.Adj z w ∧ Far z w := by
    intro z hz
    have hzJ := hTJ (hZT hz)
    obtain ⟨t, ht, htz⟩ := exists_mem_ne hZ2 z
    have htJ : t ∈ J.erase z := mem_erase.2 ⟨htz, hTJ (hZT ht)⟩
    obtain ⟨v, hv, hvt⟩ : ∃ v ∈ K.erase z, ¬ (R G (K.erase z)).Reachable t v := by
      by_contra! h
      exact hcut z (hJK hzJ) (hJ2 z hzJ) (conn_of_hub h)
    have hFv : Far z v := ⟨hv, fun u hu hr =>
      hvt ((Reachable.mono (R_mono (erase_subset_erase z hJK)) (hZc z hz t htJ u hu)).trans hr)⟩
    obtain ⟨p⟩ := hK v (mem_of_mem_erase hv) z (hJK hzJ)
    refine walk_exit (Far z) (fun h => notMem_erase z K h.1) (fun a b ha hb hbz hab => ?_) p hFv
    exact ⟨mem_erase.2 ⟨hbz, hb⟩, fun u hu hr => ha.2 u hu
      (hr.trans (Adj.reachable (G := R G _) ⟨hab.symm, mem_erase.2 ⟨hbz, hb⟩, ha.1⟩))⟩
  obtain ⟨z0, hz0⟩ := card_pos.1 (by omega : 0 < Z.card)
  have : Nonempty α := ⟨z0⟩
  choose! f hfa hff using hfar
  have hfK : ∀ z ∈ Z, f z ∈ K := fun z hz => mem_of_mem_erase (hff z hz).1
  have hfJ : ∀ z ∈ Z, ∀ u ∈ J, u ≠ z → u ≠ f z ∧ ¬ G.Adj (f z) u := fun z hz u hu huz =>
    ⟨fun h => (hff z hz).2 u (mem_erase.2 ⟨huz, hu⟩) (h ▸ Reachable.refl _),
     fun h => (hff z hz).2 u (mem_erase.2 ⟨huz, hu⟩)
      (Adj.reachable (G := R G _) ⟨h.symm, mem_erase.2 ⟨huz, hJK hu⟩, (hff z hz).1⟩)⟩
  have hfnJ : ∀ z ∈ Z, f z ∉ J := fun z hz h => (hfJ z hz (f z) h (ne_of_mem_erase (hff z hz).1)).1 rfl
  have hff' : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → f z ≠ f z' ∧ ¬ G.Adj (f z) (f z') := by
    intro z hz z' hz' hzz'
    have hz'J : z' ∈ J.erase z := mem_erase.2 ⟨Ne.symm hzz', hTJ (hZT hz')⟩
    have hf'K : f z' ∈ K.erase z := mem_erase.2
      ⟨fun h => hfnJ z' hz' (by rw [h]; exact hTJ (hZT hz)), hfK z' hz'⟩
    have hr : (R G (K.erase z)).Reachable z' (f z') :=
      Adj.reachable ⟨hfa z' hz', mem_erase.2 ⟨Ne.symm hzz', hJK (hTJ (hZT hz'))⟩, hf'K⟩
    exact ⟨fun h => (hff z hz).2 z' hz'J (h ▸ hr),
      fun h => (hff z hz).2 z' hz'J (hr.trans (Adj.reachable ⟨h.symm, hf'K, (hff z hz).1⟩))⟩
  have hgrow : ∀ Z' ⊆ Z, (G.induce ((T ∪ Z'.image f : Finset α) : Set α)).IsTree ∧
      Conn G (J ∪ Z'.image f) := by
    intro Z' hZ'
    induction Z' using Finset.induction_on with
    | empty =>
      rw [image_empty, union_empty, union_empty]
      exact ⟨hT, hJ⟩
    | insert z Z' hz ih =>
      have hzZ := hZ' (mem_insert_self z Z')
      have hne : ∀ z' ∈ Z', z ≠ z' := fun z' hz' e => hz (e ▸ hz')
      obtain ⟨ih1, ih2⟩ := ih ((subset_insert z Z').trans hZ')
      rw [image_insert, union_insert, union_insert]
      refine ⟨ih1.induce_insert_of_unique_adj ?_ (mem_union_left _ (hZT hzZ)) (hfa z hzZ).symm ?_,
        conn_insert ih2 (mem_union_left _ (hTJ (hZT hzZ))) (hfa z hzZ).symm⟩
      · simp only [mem_union, mem_image, not_or, not_exists, not_and]
        exact ⟨fun h => hfnJ z hzZ (hTJ h), fun z' hz' h =>
          (hff' z hzZ z' (hZ' (mem_insert_of_mem hz')) (hne z' hz')).1 h.symm⟩
      · intro b hb hfb
        rcases mem_union.1 hb with hb | hb
        · by_contra hbz
          exact (hfJ z hzZ b (hTJ hb) hbz).2 hfb
        · obtain ⟨z', hz', rfl⟩ := mem_image.1 hb
          exact absurd hfb (hff' z hzZ z' (hZ' (mem_insert_of_mem hz')) (hne z' hz')).2
  obtain ⟨h1, h2⟩ := hgrow Z subset_rfl
  have hinj : Set.InjOn f Z := fun z hz z' hz' h => by_contra fun hne => (hff' z hz z' hz' hne).1 h
  refine ⟨Z.image f, fun p hp => ?_, ?_, card_image_of_injOn hinj, h1, h2, fun p hp => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 hp
    exact hfK z hz
  · rw [disjoint_right]
    intro p hp hpJ
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hp
    exact hfnJ z hz hpJ
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 hp
    -- `f z` has a single neighbour `z` in `J ∪ P`, so removing it keeps `J ∪ P` connected
    have key : ∀ y ∈ J ∪ Z.image f, G.Adj (f z) y → y = z := by
      intro y hy hfy
      rcases mem_union.1 hy with hy | hy
      · by_contra hyz
        exact (hfJ z hz y hy hyz).2 hfy
      · obtain ⟨z', hz', rfl⟩ := mem_image.1 hy
        by_cases hzz : z = z'
        · subst hzz; exact absurd rfl hfy.ne
        · exact absurd hfy (hff' z hz z' hz' hzz).2
    refine conn_sub h2 (erase_subset _ _) fun v hv hv2 => mem_erase.2 ⟨?_, hv⟩
    rintro rfl
    obtain ⟨u, hu, w, hw, huw, hfu, hfw⟩ := hv2
    exact huw ((key u hu hfu).trans (key w hw hfw).symm)

/-- The common step of Lemma Q and of the main lemma. -/
lemma step {K : Finset α} {q : ℕ} (hq : 1 ≤ q) (hQ : Q G q) (hK : RadGe G K (q + 1))
    (hcut : ∀ x ∈ K, Two G K x → ¬ Conn G (K.erase x)) :
    ∃ J T Z : Finset α, J ⊆ K ∧ Conn G J ∧ T ⊆ J ∧ (G.induce (T : Set α)).IsTree ∧ Z ⊆ T ∧
      2 ≤ Z.card ∧ 2 * q + 2 ≤ T.card ∧ 2 * (q + 1) + 2 ≤ T.card + Z.card ∧
      ∀ z ∈ Z, Conn G (J.erase z) := by
  obtain ⟨J, T, Z, hJH, hJ, hTJ, hT, hZT, hZ2, hcard, hZc⟩ := hQ _ (strip_radGe hq hK)
  have hJK : J ⊆ K := fun x hx => (mem_strip.1 (hJH hx)).1
  obtain ⟨P, hPK, hPJ, hPc, hTP, hJP, hPnc⟩ := extend hK.2.1 hcut hJK
    (fun x hx => (mem_strip.1 (hJH hx)).2) hJ hTJ hT hZT hZ2 hZc
  have hcardTP : (T ∪ P).card = T.card + P.card :=
    card_union_of_disjoint (disjoint_of_subset_left hTJ hPJ)
  exact ⟨J ∪ P, T ∪ P, P, union_subset hJK hPK, hJP, union_subset_union hTJ subset_rfl, hTP,
    subset_union_right, by omega, by omega, by omega, hPnc⟩

lemma exists_min [Fintype α] (P : Finset α → Prop) {S : Finset α} (hS : P S) :
    ∃ K, P K ∧ ∀ x ∈ K, ¬ P (K.erase x) := by
  classical
  obtain ⟨K, hK, hmin⟩ := (univ.powerset.filter P).exists_min_image card ⟨S, by simpa using hS⟩
  refine ⟨K, (mem_filter.1 hK).2, fun x hx hP => ?_⟩
  have h1 := hmin _ (by simpa using hP)
  have h2 := card_erase_of_mem hx
  have h3 := card_pos.2 ⟨x, hx⟩
  omega

/-- **Lemma Q.** A graph of radius at least `q ≥ 1` contains a connected `J`, an induced tree
`T ⊆ J` and non-cut vertices `Z ⊆ T` of `J` with `|Z| ≥ 2` and `|T| + |Z| ≥ 2q + 2`. -/
theorem lemmaQ [Fintype α] : ∀ q, 1 ≤ q → Q G q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base =>
    intro H hH
    obtain ⟨a, ha⟩ := hH.1
    obtain ⟨b, hb, hab⟩ := hH.2.2 a ha
    obtain ⟨p, hp⟩ := (hH.2.1 a ha b hb).exists_walk_length_eq_dist
    have e := p.adj_getVert_succ (i := 0) (by omega)
    rw [Walk.getVert_zero] at e
    have hac : a ≠ p.getVert 1 := e.1.ne
    have hsing : ∀ z ∈ ({a, p.getVert 1} : Finset α), Conn G (({a, p.getVert 1} : Finset α).erase z) := by
      intro z hz u hu v hv
      have : u = v := by
        simp only [mem_erase, mem_insert, mem_singleton] at hz hu hv
        rcases hz with rfl | rfl <;> rcases hu with ⟨h1, rfl | rfl⟩ <;>
          rcases hv with ⟨h2, rfl | rfl⟩ <;> simp_all
      exact this ▸ Reachable.refl _
    refine ⟨{a, p.getVert 1}, {a, p.getVert 1}, {a, p.getVert 1}, ?_, ?_, subset_rfl, ?_,
      subset_rfl, by rw [card_pair hac], by rw [card_pair hac], hsing⟩
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      exacts [ha, e.2.2]
    · exact conn_insert (fun u hu v hv => by rw [mem_singleton.1 hu, mem_singleton.1 hv])
        (mem_singleton_self _) e.1
    · exact (tree_single _).induce_insert_of_unique_adj (by simpa using hac) (mem_singleton_self _)
        e.1 fun c hc _ => mem_singleton.1 hc
  | succ q hq ih =>
    intro H hH
    obtain ⟨K, ⟨hKH, hK⟩, hmin⟩ :=
      exists_min (fun K => K ⊆ H ∧ RadGe G K (q + 1)) ⟨subset_rfl, hH⟩
    have hcrit : ∀ x ∈ K, ¬ RadGe G (K.erase x) (q + 1) :=
      fun x hx h => hmin x hx ⟨(erase_subset x K).trans hKH, h⟩
    by_cases hA : ∃ x ∈ K, Conn G (K.erase x) ∧ Two G K x
    · -- every vertex of `K` is a non-cut vertex: a geodesic gives the tree
      obtain ⟨x, hx, hxP⟩ := hA
      have hall : ∀ y ∈ K, Conn G (K.erase y) ∧ Two G K y := fun y hy => by
        obtain ⟨p⟩ := hK.2.1 x hx y hy
        exact propagate _ (fun a ha b hb hPa hab =>
          closure (by omega) hK ha hPa.1 hPa.2 (hcrit a ha) hb hab) p hx hxP
      obtain ⟨a, ha⟩ := hK.1
      obtain ⟨b, hb, hab⟩ := hK.2.2 a ha
      obtain ⟨p, hp⟩ := (hK.2.1 a ha b hb).exists_walk_length_eq_dist
      have hsub : p.support.toFinset ⊆ K := fun v hv => supp_mem p ha v (List.mem_toFinset.1 hv)
      have hcard : p.support.toFinset.card = p.length + 1 := by
        rw [List.toFinset_card_of_nodup (p.isPath_of_length_eq_dist hp).support_nodup,
          p.length_support]
      refine ⟨K, p.support.toFinset, p.support.toFinset, hKH, hK.2.1, hsub, ?_, subset_rfl,
        by omega, by omega, fun z hz => (hall z (hsub hz)).1⟩
      rw [← induce_R hsub]
      exact p.induce_support_isTree_of_length_eq_dist hp
    · push Not at hA
      obtain ⟨J, T, Z, hJK, hJ, hTJ, hT, hZT, hZ2, -, hcard, hZc⟩ :=
        step hq ih hK fun x hx hx2 hxc => hA x hx hxc hx2
      exact ⟨J, T, Z, hJK.trans hKH, hJ, hTJ, hT, hZT, hZ2, hcard, hZc⟩

/-- **Main lemma.** A graph with a leaf and radius `r ≥ 2` has an induced tree on `2r` vertices. -/
lemma main_leaf [Fintype α] [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) (hG : RadGe G univ r)
    {l : α} (hl : G.degree l = 1) : ∃ T : Finset α, (G.induce (T : Set α)).IsTree ∧ 2 * r ≤ T.card := by
  obtain ⟨K, ⟨hlK, hK⟩, hmin⟩ := exists_min (fun K => l ∈ K ∧ RadGe G K r) ⟨mem_univ l, hG⟩
  have hl2 : ¬ Two G K l := by
    rintro ⟨u, -, w, -, huw, hu, hw⟩
    have h1 : ({u, w} : Finset α) ⊆ G.neighborFinset l := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl <;> simpa
    have h2 := card_le_card h1
    rw [card_pair huw, card_neighborFinset_eq_degree, hl] at h2
    omega
  have hcut : ∀ x ∈ K, Two G K x → ¬ Conn G (K.erase x) := by
    intro x hx hx2 hxc
    obtain ⟨p⟩ := hK.2.1 x hx l hlK
    refine hl2 (propagate (fun y => Conn G (K.erase y) ∧ Two G K y) (fun a ha b hb hPa hab =>
      closure hr hK ha hPa.1 hPa.2 (fun h => hmin a ha ⟨mem_erase.2 ⟨?_, hlK⟩, h⟩) hb hab)
      p hx ⟨hxc, hx2⟩).2
    rintro rfl
    exact hl2 hPa.2
  have hK' : RadGe G K (r - 1 + 1) := by rwa [Nat.sub_add_cancel (by omega)]
  obtain ⟨-, T, -, -, -, -, hT, -, -, hcard, -, -⟩ :=
    step (by omega) (lemmaQ (r - 1) (by omega)) hK' hcut
  exact ⟨T, hT, by omega⟩

end Sets

section Final

variable [Fintype α] [DecidableEq α] [Nontrivial α]

omit [DecidableEq α] in
lemma radGe_univ {G : SimpleGraph α} (h : G.Connected) : RadGe G univ G.radius.toNat := by
  have hR : R G univ = G := by ext; simp
  refine ⟨univ_nonempty, fun a _ b _ => by rw [hR]; exact h.preconnected a b, fun a _ => ?_⟩
  obtain ⟨b, hb⟩ := G.exists_edist_eq_eccent_of_finite a
  refine ⟨b, mem_univ b, ?_⟩
  rw [hR]
  apply ENat.toNat_le_of_le_natCast
  rw [(h.preconnected a b).coe_dist_eq_edist, hb]
  exact radius_le_eccent

/-- A diametral geodesic is an induced tree with `diam + 1` vertices. -/
theorem diam_add_one_le_largestInducedTreeSize (G : SimpleGraph α) :
    G.diam + 1 ≤ largestInducedTreeSize G := by
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  by_cases hr : G.Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have hT := p.induce_support_isTree_of_length_eq_dist hp
    have hcard : p.support.toFinset.card = p.length + 1 := by
      rw [List.toFinset_card_of_nodup (p.isPath_of_length_eq_dist hp).support_nodup,
        p.length_support]
    have := card_le_largestInducedTreeSize hT
    omega
  · have : G.dist u v = 0 := SimpleGraph.dist_eq_zero_of_not_reachable hr
    have := G.one_le_largestInducedTreeSize
    omega

/-- **WOWII Conjecture 84**, with the statement of `formal-conjectures`. -/
theorem conjecture84 (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hδ : 0 < G.minDegree) :
    2 * (G.radius.toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  have hd := diam_add_one_le_largestInducedTreeSize G
  have hr : G.radius.toNat ≤ G.diam :=
    ENat.toNat_le_toNat G.radius_le_ediam (connected_iff_ediam_ne_top.mp h)
  have hδ' : (1 : ℝ) ≤ G.minDegree := by exact_mod_cast hδ
  rw [div_le_iff₀ (by linarith)]
  rcases Nat.lt_or_ge G.minDegree 2 with h1 | h2
  · have key : 2 * G.radius.toNat ≤ largestInducedTreeSize G := by
      obtain ⟨l, hl⟩ := G.exists_minimal_degree_vertex
      rcases Nat.lt_or_ge G.radius.toNat 2 with hr2 | hr2
      · omega
      · obtain ⟨T, hT, hc⟩ := main_leaf hr2 (radGe_univ h) (l := l) (by omega)
        exact hc.trans (card_le_largestInducedTreeSize hT)
    have : (G.minDegree : ℝ) = 1 := by exact_mod_cast (by omega : G.minDegree = 1)
    rw [this, mul_one]
    exact_mod_cast key
  · have h3 : (G.radius.toNat : ℝ) ≤ largestInducedTreeSize G := by
      exact_mod_cast (by omega : G.radius.toNat ≤ largestInducedTreeSize G)
    have h2' : (2 : ℝ) ≤ G.minDegree := by exact_mod_cast h2
    nlinarith [(Nat.cast_nonneg G.radius.toNat : (0 : ℝ) ≤ _)]

end Final

end Conj84

#print axioms Conj84.conjecture84
