Theory fundamental

Ancestors arithmetic bitstring pair pred_set probability extreal finite_map fsgraph genericGraph real rich_list sigma_algebra lebesgue list martingale measure topology

Libs donotexpandLib useful_tacticsLib realLib dep_rewrite ConseqConv;

(* -------------------------------------------------------------------------- *)
(* When looking for theorems to move into the HOL standard library, check     *)
(* treeScript for some relatively fundamental theorems                        *)
(* -------------------------------------------------------------------------- *)

(* -------------------------------------------------------------------------- *)
(* TAKE-ing can only decrease lengths                                         *)
(* -------------------------------------------------------------------------- *)
Theorem EQ_TAKE_LENGTH_IMP_LENGTH_LEQ:
  ∀k l1 l2.
    l2 = TAKE k l1 ⇒ LENGTH l2 ≤ LENGTH l1
Proof
  rpt strip_tac
  >> gvs[]
  >> gvs[LENGTH_TAKE_EQ]
QED

(* -------------------------------------------------------------------------- *)
(* This is probably simply a better theorem than IS_PREFIX_EQ_TAKE, because   *)
(* it avoids the existential quantifier                                       *)
(* -------------------------------------------------------------------------- *)
Theorem IS_PREFIX_EQ_TAKE_2:
  ∀l l1.
    l1 ≼ l ⇔
      l1 = TAKE (LENGTH l1) l
Proof
  rpt strip_tac
  >> gvs[IS_PREFIX_EQ_TAKE]
  >> EQ_TAC
  >- (rpt strip_tac >> gvs[LENGTH_TAKE_EQ])
  >> rpt strip_tac
  >> qexists ‘LENGTH l1’
  >> gvs[]
  >> metis_tac[EQ_TAKE_LENGTH_IMP_LENGTH_LEQ]
QED

Theorem bitwise_append:
  ∀f bs1 bs2 cs1 cs2.
    LENGTH bs1 = LENGTH bs2 ∧
    LENGTH cs1 = LENGTH cs2 ⇒
    bitwise f (bs1 ++ cs1) (bs2 ++ cs2) = bitwise f bs1 bs2 ++ bitwise f cs1 cs2
Proof
  rpt strip_tac
  >> gvs[bitwise_def]
  >> gvs[GSYM ZIP_APPEND, MAP_APPEND]
QED

Theorem bxor_append:
  ∀bs1 bs2 cs1 cs2.
    LENGTH bs1 = LENGTH bs2 ∧
    LENGTH cs1 = LENGTH cs2 ⇒
    bxor (bs1 ++ cs1) (bs2 ++ cs2) = bxor bs1 bs2 ++ bxor cs1 cs2
Proof
  gvs[bxor_def, bitwise_append]
QED

Theorem BIGUNION_IMAGE_INTER:
  ∀S1 S2 F.
    BIGUNION (IMAGE (λx. S1 ∩ F x) S2) = S1 ∩ BIGUNION (IMAGE (λx. F x) S2)
Proof
  rpt strip_tac
  >> simp[EXTENSION, Excl "IN_BIGUNION"]
  >> rpt strip_tac
  >> EQ_TAC
  >- (rpt strip_tac >> gvs[] >> metis_tac[])
  >> rpt strip_tac
  >> gvs[]
  >> qexists ‘S1 ∩ F' x'’
  >> conj_tac >- simp[]
  >> qexists ‘x'’ >> simp[]
QED

Theorem IMAGE_CHANGE_FUN:
  ∀f g S.
    (∀x. x ∈ S ⇒ f x = g x) ⇒
    IMAGE f S = IMAGE g S
Proof
  rpt strip_tac
  >> ASM_SET_TAC[]
QED

(* -------------------------------------------------------------------------- *)
(* TODO: Perhaps this should be a congruence rule?                            *)
(* -------------------------------------------------------------------------- *)
Theorem FUN_FMAP_EQ_THM:
  ∀f g S.
    FINITE S ⇒
    (FUN_FMAP f S = FUN_FMAP g S ⇔ (∀x. x ∈ S ⇒ f x = g x))
Proof
  rpt strip_tac
  >> EQ_TAC >> rpt strip_tac
  >- (qpat_x_assum ‘FUN_FMAP f S' = FUN_FMAP g S'’ (fn th => assume_tac (Q.AP_TERM ‘λf. f ' x’ th)) >> gvs[]
      >> gvs[FUN_FMAP_DEF]
     )
  >> irule (iffLR fmap_EQ_THM)
  >> rpt strip_tac >> gvs[]
  >> gvs[FUN_FMAP_DEF]
QED

Theorem FUN_FMAP_EQ_THM2:
  ∀f g S1 S2.
    FINITE S1 ∧
    FINITE S2 ⇒
    (FUN_FMAP f S1 = FUN_FMAP g S2 ⇔ S1 = S2 ∧ (∀x. x ∈ S1 ⇒ f x = g x))
Proof
  rpt gen_tac >> strip_tac
  >> EQ_TAC >> strip_tac
  >- (‘S1 = S2’ suffices_by (strip_tac >> gvs[] >> gen_tac >> strip_tac
                             >> irule (iffLR FUN_FMAP_EQ_THM)
                             >> qexists ‘S1’ >> simp[])
      >> ‘FDOM (FUN_FMAP f S1) = FDOM (FUN_FMAP g S2)’ by simp[Excl "FDOM_FMAP"]
      >> pop_assum mp_tac >> simp[])
  >> gvs[]
  >> simp[FUN_FMAP_EQ_THM]
QED

Theorem FDOM_DRESTRICT_SUBSET[simp]:
  ∀f S.
    FDOM (DRESTRICT f S) ⊆ S
Proof
  rpt strip_tac
  >> gvs[FDOM_DRESTRICT]
QED

(* Similar to CARD_PSUBSET *)
Theorem order_psubset:
  ∀g1 : fsgraph g2 : fsgraph.
    nodes g1 ⊂ nodes g2 ⇒ order g1 < order g2
Proof
  rpt strip_tac
  >> gvs[gsize_def]
  >> gvs[CARD_PSUBSET]
QED

Theorem ALL_DISTINCT_PREFIX:
  ∀ls1 ls2.
    ls1 ≼ ls2 ∧
    ALL_DISTINCT ls2 ⇒
    ALL_DISTINCT ls1
Proof
  rpt strip_tac
  >> metis_tac[ALL_DISTINCT_TAKE, IS_PREFIX_EQ_TAKE']
QED

Theorem prefix_mem:
  ∀vs1 vs2 v.
    vs1 ≼ vs2 ∧
    MEM v vs1 ⇒
    MEM v vs2
Proof
  Induct_on ‘vs1’ >> gvs[]
  >> rpt gen_tac
  >> disch_tac
  >> Cases_on ‘vs2’ >> gvs[]
QED

Theorem adjacent_prefix:
  ∀vs1 vs2 v1 v2.
    vs1 ≼ vs2 ∧
    adjacent vs1 v1 v2 ⇒
    adjacent vs2 v1 v2
Proof
  Induct_on ‘vs2’ >> gvs[] >> rpt strip_tac
  >> namedCases_on ‘vs1’ ["", "v vs1"] >> gvs[]
  >> namedCases_on ‘vs2’ ["", "v vs2"] >> gvs[]
  >> gvs[adjacent_iff]
  >> Cases_on ‘h = v1 ∧ v = v2’ >> gvs[]
  >> disj2_tac
  >> last_x_assum irule
  >> qexists ‘vs1'’
  >> gvs[]
  >> namedCases_on ‘vs1'’ ["", "v vs1"] >> gvs[]
  >> gvs[adjacent_iff]
QED

Theorem walk_subwalk_prefix:
  ∀g vs1 vs2.
    vs1 ≠ [] ∧
    vs1 ≼ vs2 ∧
    walk g vs2 ⇒
    walk g vs1
Proof
  rpt strip_tac
  >> gvs[walk_def]
  >> Cases_on ‘vs1’ >> gvs[]
  >> Cases_on ‘vs2’ >> gvs[]
  >> conj_tac
  >- (rpt strip_tac
      >- metis_tac[]
      >> metis_tac[prefix_mem]
     )
  >> rpt strip_tac
  >> first_x_assum irule
  >> irule adjacent_prefix
  >> qexists ‘h::t’
  >> gvs[]
QED

Theorem path_subpath_prefix:
  ∀g vs1 vs2.
    vs1 ≠ [] ∧
    vs1 ≼ vs2 ∧
    path g vs2 ⇒
    path g vs1
Proof
  rpt strip_tac
  >> gvs[path_def]
  >> conj_tac
  >- metis_tac[walk_subwalk_prefix]
  >> metis_tac[ALL_DISTINCT_PREFIX]
QED

Theorem TAKE_IS_PREFIX[simp]:
  ∀n ls.
    TAKE n ls ≼ ls
Proof
  rpt strip_tac
  >> metis_tac[IS_PREFIX_EQ_TAKE']
QED

Theorem path_take[simp]:
  ∀g vs i.
    i ≠ 0 ∧
    path g vs ⇒
    path g (TAKE i vs)
Proof
  rpt strip_tac
  >> irule path_subpath_prefix
  >> Cases_on ‘i’ >> Cases_on ‘vs’ >> gvs[]
  >- gvs[path_def, walk_def]
  >> qexists ‘h::t’ >> gvs[]
QED

Theorem LAST_TAKE:
  ∀i ls.
    i ≠ 0 ∧
    i ≤ LENGTH ls ⇒
    LAST (TAKE i ls) = EL (i - 1) ls
Proof
  Induct_on ‘ls’ >> gvs[]
  >> rpt strip_tac
  >> Cases_on ‘i’ >> gvs[]
  >> Cases_on ‘n’ >> gvs[]
  >> Cases_on ‘ls’ >> gvs[]
  >> last_x_assum $ qspecl_then [‘n' + 1’] assume_tac
  >> gvs[]
QED


Theorem walk_empty_not[simp]:
  ∀g.
    walk g [] ⇔ F
Proof
  gvs[walk_def]
QED

Theorem path_empty_not[simp]:
  ∀g.
    path g [] ⇔ F
Proof
  gvs[path_def]
QED

Theorem walk_cons:
  ∀g v vs.
    walk g (v::vs) ⇔ (vs = [] ∧ v ∈ nodes g ∨
                      walk g vs ∧ adjacent g v (HD vs))
Proof
  rpt strip_tac
  >> EQ_TAC
  >- (Cases_on ‘vs’ >> gvs[]
      >> rw[] >> gvs[walk_def]
      >> conj_tac
      >- metis_tac[]
      >> rw[]
      >> gvs[adjacent_rules]
     )
  >> rw[] >> gvs[walk_def]
  >> conj_tac
  >- (REVERSE $ rpt strip_tac
      >- simp[]
      >> gvs[]
      >> metis_tac[adjacent_members]
     )
  >> rpt strip_tac
  >> namedCases_on ‘vs’ ["", "v' vs"] >> gvs[]
  >> gvs[adjacent_iff]
QED

Theorem path_cons:
  ∀g v vs.
    path g (v::vs) ⇔ (vs = [] ∧ v ∈ nodes g ∨
                      path g vs ∧ adjacent g v (HD vs) ∧ ¬MEM v vs)
Proof
  rpt strip_tac
  >> gvs[path_def]
  >> gvs[walk_cons]
  >> EQ_TAC >> rw[] >> gvs[]
QED

Theorem path_drop:
  ∀g vs i.
    path g vs ∧
    i ≤ LENGTH vs - 1 ⇒
    path g (DROP i vs)
Proof
  Induct_on ‘vs’ >> gvs[]
  >> rpt strip_tac
  >> Cases_on ‘i’ >> gvs[]
  >> last_x_assum irule
  >> gvs[ADD1, path_cons]
QED

Theorem not_all_distinct_last[simp]:
  ∀v vs.
    ALL_DISTINCT (LAST (v::vs)::(v::vs)) ⇔ F
Proof
  rpt strip_tac
  >> gvs[]
  >> metis_tac[MEM_LAST, MEM]
QED

Theorem not_path_last[simp]:
  ∀g v vs.
    path g ((LAST (v::vs))::(v::vs)) ⇔ F
Proof
  rpt strip_tac
  >> gvs[path_def, Excl "ALL_DISTINCT"]
QED

Theorem walk_append:
  ∀g ls1 ls2.
    ls1 ≠ [] ∧ ls2 ≠ [] ⇒
    (walk g (ls1 ++ ls2) ⇔
       (walk g ls1 ∧ walk g ls2 ∧ adjacent g (LAST ls1) (HD ls2))
    )
Proof
  Induct_on ‘ls1’ >> gvs[]
  >> rpt strip_tac
  >> gvs[walk_cons]
  >> namedCases_on ‘ls1’ ["", "l ls1"] >> gvs[]
  >- metis_tac[adjacent_members]
  >> metis_tac[]
QED

Theorem walk_drop:
  ∀g n ls.
    n ≤ LENGTH ls - 1 ∧
    walk g ls ⇒
    walk g (DROP n ls)
Proof
  Induct_on ‘n’ >> gvs[]
  >> rpt strip_tac
  >> Cases_on ‘ls’ >> gvs[]
  >> last_x_assum irule
  >> gvs[ADD1]
  >> gvs[walk_cons]
QED

Theorem walk_take:
  ∀g n ls.
    1 ≤ n ∧
    walk g ls ⇒
    walk g (TAKE n ls)
Proof
  Induct_on ‘n’ >> gvs[]
  >> Cases_on ‘ls’ >> gvs[]
  >> rpt strip_tac
  >> gvs[walk_cons]
  >> Cases_on ‘(n = 0 ∨ t = []) ∧ h ∈ nodes g’ >> gvs[]
  >- gvs[HD_TAKE]
  >> REVERSE conj_tac
  >- (Cases_on ‘n’ >> Cases_on ‘t’ >> gvs[HD_TAKE]
      >> metis_tac[adjacent_members]
     )
  >> last_x_assum irule
  >> gvs[]
  >> Cases_on ‘n’ >> gvs[]
  >> metis_tac[adjacent_members]
QED

Theorem walk_reverse[simp]:
  ∀g ls.
    walk (g : ('a, 'b, 'c, 'd, 'e, 'f) udgraph) (REVERSE ls) ⇔ walk g ls
Proof
  rpt strip_tac
  >> Induct_on ‘ls’ >> gvs[]
  >> gvs[walk_cons]
  >> namedCases_on ‘ls’ ["", "l ls"] >> gvs[walk_append]
  >> metis_tac[adjacent_members, adjacent_SYM]
QED

Theorem TL_APPEND:
  ∀l1 l2.
    TL (l1 ++ l2) =
    if l1 = []
    then
      TL l2
    else
      TL l1 ++ l2
Proof
  rpt strip_tac
  >> rw[]
  >> Cases_on ‘l1’ >> gvs[]
QED

Theorem ALL_DISTINCT_TL:
  ∀l1.
    ALL_DISTINCT l1 ⇒
    ALL_DISTINCT (TL l1)
Proof
  rpt strip_tac
  >> Cases_on ‘l1’ >> gvs[]
QED

(* -------------------------------------------------------------------------- *)
(* NEQ is symmetric.                                                          *)
(*                                                                            *)
(* Implies instead of iff by analogy with EQ_SYM                              *)
(* -------------------------------------------------------------------------- *)
Theorem NEQ_SYM:
  ∀a b.
    a ≠ b ⇒ b ≠ a
Proof
  metis_tac[]
QED

(* -------------------------------------------------------------------------- *)
(* NEQ is symmetric                                                           *)
(*                                                                            *)
(* Named by analogy with EQ_SYM_EQ and EQ_SYM                                 *)
(* -------------------------------------------------------------------------- *)
Theorem NEQ_SYM_EQ:
  ∀a b.
    a = b ⇔ b = a
Proof
  metis_tac[]
QED

(* -------------------------------------------------------------------------- *)
(* A standardised version of CARD_PSUBSET                                     *)
(* -------------------------------------------------------------------------- *)
Theorem CARD_PSUBSET_NORM:
  ∀s t.
    FINITE s ∧
    t ⊂ s ⇒
    CARD t < CARD s
Proof
  rpt strip_tac
  >> gvs[CARD_PSUBSET]
QED


(* -------------------------------------------------------------------------- *)
(* A congruence rule which tells the simplifier to only simplify the LHS of   *)
(* an equality.                                                               *)
(* -------------------------------------------------------------------------- *)
Theorem LHS_CONG:
  ∀LHS1 LHS2 RHS.
    LHS1 = LHS2 ⇒ (LHS1 = RHS ⇔ LHS2 = RHS)
Proof
  metis_tac[]
QED

(* -------------------------------------------------------------------------- *)
(* A congruence rule which tells the simplifier to only simplify the RHS of   *)
(* an equality.                                                               *)
(* -------------------------------------------------------------------------- *)
Theorem RHS_CONG:
  ∀LHS RHS1 RHS2.
    RHS1 = RHS2 ⇒ (LHS = RHS1 ⇔ LHS = RHS2)
Proof
  metis_tac[]
QED

(* -------------------------------------------------------------------------- *)
(* A congruence rule which tells the simplifier to only simplify the          *)
(* precondition of an implies                                                 *)
(* -------------------------------------------------------------------------- *)
Theorem PRE_CONG:
  ∀PRE1 PRE2 POST.
    PRE1 = PRE2 ⇒ (PRE1 ⇒ POST ⇔ PRE2 ⇒ POST)
Proof
  metis_tac[]
QED

(* -------------------------------------------------------------------------- *)
(* A congruence rule which tells the simplifier to only simplify the          *)
(* postcondition of an implies                                                *)
(* -------------------------------------------------------------------------- *)
Theorem POST_CONG:
  ∀PRE POST1 POST2.
    POST1 = POST2 ⇒ (PRE ⇒ POST1 ⇔ PRE ⇒ POST2)
Proof
  metis_tac[]
QED

(* -------------------------------------------------------------------------- *)
(* A congruence rule which tells the simplifier to not simplify within an     *)
(* equality.                                                                  *)
(* -------------------------------------------------------------------------- *)
Theorem IGNORE_EQ_CONG:
  ∀LHS RHS.
    LHS = RHS ⇔ LHS = RHS
Proof
  metis_tac[]
QED

Theorem probability_negation_not_infty:
  ∀p : extreal.
    p ≠ +∞ ∧
    p ≠ −∞ ⇒
    (1 - p ≠ +∞) ∧ (1 - p ≠ −∞)
Proof
  rpt gen_tac >> strip_tac
  >> conj_tac
  >- (irule (cj 2 sub_not_infty)
      >> simp[])
  >> irule (cj 1 sub_not_infty)
  >> simp[]
QED

Theorem pull_out_imp_l:
  ∀b a1 a2.
    (b ∧ a1 ⇔ b ∧ a2) ⇔ (b ⇒ (a1 ⇔ a2))
Proof
  rpt gen_tac
  >> Cases_on ‘b’ >> simp[]
QED

Theorem pull_out_imp_r:
  ∀b a1 a2.
    (a1 ∧ b ⇔ a2 ∧ b) ⇔ (b ⇒ (a1 ⇔ a2))
Proof
  rpt gen_tac
  >> Cases_on ‘b’ >> simp[]
QED

Theorem FUNION_FUPDATE_SWAP:
  ∀f g x.
    (FST x ∈ FDOM f ⇒ f ' (FST x) = SND x) ⇒
    f ⊌ (g |+ x) = (f |+ x) ⊌ g
Proof
  rpt gen_tac >> strip_tac
  >> Cases_on ‘x’
  >> simp[GSYM fmap_EQ_THM]
  >> conj_tac
  >- (simp[EXTENSION] >> gen_tac >> EQ_TAC >> disch_tac >> gvs[])
  >> gen_tac >> strip_tac
  >- (gvs[]
      >> simp[FUNION_DEF]
      >> Cases_on ‘q = x’ >> simp[FAPPLY_FUPDATE_THM]
      >> gvs[])
  >- (gvs[]
      >> simp[FUNION_DEF, FAPPLY_FUPDATE_THM])
  >> simp[FUNION_DEF, FAPPLY_FUPDATE_THM]
  >> rw[] >> gvs[]
QED

Theorem FUN_FMAP_FUNION:
  ∀f g S1 S2.
    FINITE S1
    ∧ FINITE S2 ⇒
    FUN_FMAP f S1 ⊌ FUN_FMAP g S2 = FUN_FMAP
                                    (λx. if x ∈ S1 then f x else g x)
                                    (S1 ∪ S2)
Proof
  rpt gen_tac >> strip_tac
  >> simp[GSYM fmap_EQ_THM]
  >> gen_tac >> strip_tac
  >> simp[FUNION_DEF, FUN_FMAP_DEF]
QED

Theorem drag_and_out_of_iff:
  ∀b1 b2 b3.
    (b1 ∧ b2 ⇔ b1 ∧ b3) ⇔ (b1 ⇒ (b2 ⇔ b3))
Proof
  rpt gen_tac
  >> Cases_on ‘b1’ >> simp[]
QED

Theorem zero_div_alt:
  ∀x y.
    x = 0 ∧
    y ≠ 0 ⇒
    x / y = 0
Proof
  simp[zero_div]
QED

Theorem DRESTRICT_FUN_FMAP:
  ∀f S1 S2.
    FINITE S1 ∧
    FINITE S2 ⇒
    DRESTRICT (FUN_FMAP f S1) S2 = FUN_FMAP f (S1 ∩ S2)
Proof
  rpt gen_tac >> strip_tac
  >> irule (iffLR fmap_EQ_THM)
  >> conj_tac
  >- (gen_tac >> strip_tac
      >> gvs[FDOM_DRESTRICT, FUN_FMAP_DEF, DRESTRICT_DEF]
     )
  >> simp[FDOM_DRESTRICT]
QED

Theorem EXTREAL_PROD_IMAGE_MUL:
  ∀s f g.
    FINITE s ⇒
    ∏ f s * ∏ g s = ∏ (λx. f x * g x) s
Proof
  rpt gen_tac >> strip_tac
  >> Induct_on ‘s’ using FINITE_INDUCT
  >> conj_tac
  >- simp[]
  >> gen_tac >> strip_tac >> gen_tac >> strip_tac
  >> simp[EXTREAL_PROD_IMAGE_PROPERTY]
  >> simp[DELETE_NON_ELEMENT_RWT]
  >> simp[AC mul_assoc mul_comm]
QED

Theorem IFF_SYM:
  ∀a b.
    (a ⇔ b) ⇔ (b ⇔ a)
Proof
  rpt gen_tac
  >> Cases_on ‘a’ >> simp[]
QED


(* -------------------------------------------------------------------------- *)
(* A version of PROB_EMPTY which has been added to the stateful simpset       *)
(* -------------------------------------------------------------------------- *)
Theorem PROB_EMPTY_STATEFUL_SIMPSET[simp]:
  ∀p. prob_space p ⇒ prob p ∅ = 0
Proof
  gvs[PROB_EMPTY]
QED

(* -------------------------------------------------------------------------- *)
(* I'm surprised this theorem doesn't exist yet. Perhaps it could be added?   *)
(* -------------------------------------------------------------------------- *)
Theorem INTER_DIFF[simp]:
  ∀S T.
    S ∩ (S DIFF T) = S DIFF T
Proof
  ASM_SET_TAC[]
QED

Theorem INTER_INTER_L[simp]:
  ∀S T.
    S ∩ S ∩ T = S ∩ T
Proof
  ASM_SET_TAC[]
QED

Theorem INTER_INTER_R[simp]:
  ∀S T.
    S ∩ T ∩ T = S ∩ T
Proof
  ASM_SET_TAC[]
QED

Theorem COND_PROB_INTER_ID:
  ∀sp e1 e2.
    prob_space sp ∧
    e1 INTER e2 IN events sp ∧
    e2 IN events sp ==>
    cond_prob sp (e1 INTER e2) e2 = cond_prob sp e1 e2
Proof
  rw[]
  >> gvs[cond_prob_def]
QED

(* -------------------------------------------------------------------------- *)
(* I think that it's better to have the preconditions x ≠ +∞ and x ≠ −∞ than  *)
(* to require that the extreal has the form Normal r, because then I can use  *)
(* it in situations where I have an arbitrary extreal in that position,       *)
(* rather than having to have a Normal r in that position                     *)
(* -------------------------------------------------------------------------- *)
Theorem div_mul_refl_alt:
  ∀a b : extreal.
    b ≠ 0 ∧
    b ≠ +∞ ∧
    b ≠ −∞ ⇒
    a / b * b = a
Proof
  rw[] >> Cases_on ‘b’ >> gvs[div_mul_refl]
QED

Theorem less_half_less_one_extreal:
  ∀x : extreal.
    x < 1 / 2 ⇒ x < 1
Proof
  gen_tac
  >> Cases_on ‘x’ >> simp[]
  >> Q.SUBGOAL_THEN ‘1 / 2 = Normal (1 / 2)’ (fn th => PURE_ONCE_REWRITE_TAC[th])
  >- simp[GSYM extreal_div_eq, extreal_of_num_def]
  >> PURE_ONCE_REWRITE_TAC[extreal_lt_eq]
  >> strip_tac
  >> irule REAL_LT_TRANS
  >> qexists ‘1/2’
  >> simp[]
QED

Theorem bnot_cons:
  ∀b bs.
    bnot (b::bs) = (¬b)::(bnot bs)
Proof
  rpt gen_tac
  >> simp[bnot_def]
QED

(* -------------------------------------------------------------------------- *)
(* ¬b ⇔ b doesn't seem to automatically simplify for some reason, so I add    *)
(* this to ensure that it does                                                *)
(* -------------------------------------------------------------------------- *)
Theorem not_b_iff_b[simp]:
  ∀b.
    (¬b ⇔ b) ⇔ F
Proof
  Cases_on ‘b’ >> simp[]
QED

Theorem le_div_alt:
  ∀y z : extreal.
    0 ≤ y ∧ 0 < z ∧ z ≠ +∞ ⇒ 0 ≤ y / z
Proof
  Cases_on ‘z’ >> rw[le_div]
QED

Theorem POW_SING:
  ∀x.
    POW {x} = {∅; {x}}
Proof
  simp[POW_DEF, EXTENSION]
  >> gen_tac >> gen_tac
  >> EQ_TAC >> strip_tac
  >- (Cases_on ‘x'’ >> gvs[])
  >- (Cases_on ‘x'’ >> gvs[]
      >> Cases_on ‘t’ >> gvs[]
      >> Cases_on ‘t'’ >> gvs[]
      >> metis_tac[])
  >> simp[SUBSET_DEF]
QED

Theorem MAP_CONST:
  ∀c ls.
    MAP (λx. c) ls = REPLICATE (LENGTH ls) c
Proof
  rpt gen_tac
  >> Induct_on ‘ls’
  >- simp[]
  >> gen_tac
  >> simp[]
QED

Theorem ALGEBRA_CONG:
  ∀s1 s2 sp1 sp2.
    s1 = s2 ∧ sp1 = sp2 ⇒ (s1, sp1) : α algebra = (s2, sp2)
Proof
  simp[]
QED

Theorem ALGEBRA_CONG_ALT:
  ∀x y.
    space x = space y ∧ subsets x = subsets y ⇒ x : α algebra = y : α algebra
Proof
  rpt gen_tac
  >> PairCases_on ‘x’ >> PairCases_on ‘y’
  >> simp[]
QED

Theorem PROB_SPACE_CONG:
  ∀sp1 sp2 sts1 sts2 ms1 ms2.
    sp1 = sp2 ∧ sts1 = sts2 ∧ ms1 = ms2 ⇒ (sp1, sts1, ms1) : α m_space = (sp2, sts2, ms2)
Proof
  simp[]
QED

Theorem PROB_SPACE_CONG_ALT:
  ∀sp1 sp2.
    p_space sp1 = p_space sp2 ∧ events sp1 = events sp2 ∧ prob sp1 = prob sp2 ⇒
    sp1 = sp2
Proof
  rpt gen_tac
  >> PairCases_on ‘sp1’ >> PairCases_on ‘sp2’
  >> simp[p_space_def, events_def, prob_def]
QED
