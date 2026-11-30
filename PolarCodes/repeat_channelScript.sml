(* ========================================================================== *)
(*   Edited by Gemini (Google DeepMind AI agent):                             *)
(*   Removed unused ancestor theory `pispace` from `Ancestors` so that        *)
(*   `repeat_channelTheory` and downstream `PolarCodes` theories do not       *)
(*   depend on `pispaceScript.sml` (which contains pre-existing `cheat`       *)
(*   tactics). All definitions and theorems in this file are unchanged.       *)
(* ========================================================================== *)

Theory repeat_channel

Ancestors arithmetic bitstring bxor_lemmas combin fundamental interleave jared_yeager_prod_list lifting list martingale measure memoryless_channel pred_set probability rich_list sigma_algebra transfer trivial

Libs ConseqConv dep_rewrite liftLib realLib transferLib;

val _ = hide "W";

(* -------------------------------------------------------------------------- *)
(* TODO: move the definitions that help to define prod_list based on          *)
(* pi_measure_space into their own file, perhaps                              *)
(* -------------------------------------------------------------------------- *)

(* -------------------------------------------------------------------------- *)
(* Important theorems:                                                        *)
(* - Definition of repeat channel (repeat_channel0_def)                       *)
(* -                                                                          *)
(* -------------------------------------------------------------------------- *)

(* -------------------------------------------------------------------------- *)
(* Given a memoryless channel, transform it into n parallel instances of that *)
(* channel.                                                                   *)
(* -------------------------------------------------------------------------- *)
Definition repeat_channel0_def:
  repeat_channel0 (W : (α -> bool) # (β algebra) # (α -> β measure)) (n : num) =
  (cross_list (REPLICATE n (mcdomain0 W)),
   sigma_list (REPLICATE n (mcsigma0 W)),
   λrepeated_inputs.
     prob (prod_list (MAP (mcprob_space0 W) repeated_inputs))
  )
  : (α list -> bool) # (β list algebra) # (α list -> β list measure)
End

Theorem mcdomain0_repeat_channel0:
  ∀W n.
    mcdomain0 (repeat_channel0 W n) = cross_list (REPLICATE n (mcdomain0 W))
Proof
  simp[mcdomain0_def, repeat_channel0_def]
QED

Theorem wf_memoryless_channel_repeat_channel0:
  ∀W n.
    wf_memoryless_channel W ⇒
    wf_memoryless_channel (repeat_channel0 W n)
Proof
  rpt gen_tac >> strip_tac
  (* Would be good but fails for some reason, so we instead do this manually
    >> namedCases_on ‘W’ ["channel_dom output_algebra channel_func"]*)
  >> PairCases_on ‘W’
  >> rename1 ‘wf_memoryless_channel (channel_dom, (output_space, output_algebra), channel_func)’
  (* *)
  >> gvs[wf_memoryless_channel_def,mcprob_space0_def]
  >> conj_tac
  >- (pop_assum kall_tac >> gs[mcsigma0_def,repeat_channel0_def]
      >> Induct_on ‘n’ >> rw[sigma_list_def]
      >- simp[GSYM fundamentalTheory.POW_SING,POW_SIGMA_ALGEBRA]
      >> irule martingaleTheory.sigma_algebra_general_sigma
      >> simp[SIGMA_ALGEBRA_SUBSET_CLASS])
  >> gen_tac
  >> gvs[repeat_channel0_def, mcchannel0_def, mcdomain0_def,
         mccodomain0_def, mcsigma0_def, mcprob_space0_def, mcevents0_def]
  >> strip_tac
  (* The inner bit here is just the product probability space *)
  >> qmatch_goalsub_abbrev_tac ‘prob_space (_,_,prob measure_prob_space)’
  >> qmatch_goalsub_abbrev_tac ‘prob_space prod_prob_space’
  >> sg ‘prod_prob_space = measure_prob_space’
  >- (simp[Abbr ‘prod_prob_space’]
      >> qmatch_goalsub_abbrev_tac ‘FST (measure_prob_space_sigma)’
      >> qsuff_tac ‘measure_prob_space_sigma = event_space measure_prob_space’
      >- simp[PROB_SPACE_REDUCE]
      >> simp[Abbr ‘measure_prob_space_sigma’, Abbr ‘measure_prob_space’]
      >> simp[p_space_prod_list]
      >> simp[MAP_MAP_o, mcprob_space0_def, o_DEF, mccodomain0_def,
              mcevents0_def, mcsigma0_def, mcchannel0_def]
      >> simp[p_space_def]
      >> simp[MAP_CONST]
      >> irule ALGEBRA_CONG_ALT
      >> conj_tac
      >- (simp[space_sigma_list]
          >> drule length_in_cross_list
          >> simp[])
      >> simp[events_prod_list, MAP_MAP_o, o_DEF]
      >> qmatch_goalsub_abbrev_tac ‘_ = subsets (sigma_list (MAP f x))’
      >> Q.SUBGOAL_THEN ‘f = λx. (output_space, output_algebra)’
          (fn th => PURE_ONCE_REWRITE_TAC[th])
      >- (simp[Abbr ‘f’]
          >> simp[FUN_EQ_THM]
          >> gen_tac
          >> conj_tac
          >- (gen_tac
              >> simp[mcprob_space0_def, mccodomain0_def, mcevents0_def,
                      mcchannel0_def, mcsigma0_def, p_space_def])
          >> gen_tac
          >> simp[mcprob_space0_def, mccodomain0_def, mcevents0_def,
                  mcsigma0_def, mcchannel0_def, events_def]
         )
      >> simp[Abbr ‘f’]
      >> simp[MAP_CONST]
      >> drule length_in_cross_list
      >> simp[]
     )
  >> simp[Abbr ‘prod_prob_space’, Abbr ‘measure_prob_space’]
  >> pop_assum kall_tac
  (* *)
  >> irule prob_space_prod_list
  >> simp[ALL_EL_MAP]
  >> simp[EVERY_MEM]
  >> gen_tac >> strip_tac
  >> simp[mcprob_space0_def, mccodomain0_def, mcevents0_def, mcchannel0_def,
          mcsigma0_def]
  >> last_x_assum irule
  >> drule_all in_cross_list_mem >> strip_tac
  >> gvs[]
  >> pop_assum mp_tac
  >> DEP_PURE_ONCE_REWRITE_TAC[EL_REPLICATE]
  >> conj_tac
  >- (drule length_in_cross_list
      >> simp[])
  >> simp[]
(* OUTDATED
  >> last_x_assum (fn th => irule (cj 1 th))
  >> qpat_x_assum ‘∀x y. _ ∧ _ ⇒ m_space _ = m_space _ ∧ _’ kall_tac
  >> drule_all in_cross_list_mem >> strip_tac
  >> gvs[]
  >> ‘LENGTH x = n’ by (drule length_in_cross_list >> simp[])
  >> gvs[]
          >> gvs[EL_REPLICATE]
          (* Step 2: Prove that each probability distribution has the same sample space
     and sigma algebra *)
          >> rpt gen_tac >> strip_tac
          (* We don't need to know that our inductive part is a probability space: we've
     already proven that we have a probability space, now we are proving the
     second part *)
          >> qpat_x_assum ‘∀x. _ ⇒ prob_space _’ kall_tac
          (* Expand basic relevant definitions, to simplify *)
                          >> gvs[mcdomain0_def, mcchannel0_def, repeat_channel0_def]
                          (* Prove that x and y have the same length, to help us when inducting on x,
     so we can simultaneously break down y. *)
                          >> sg ‘LENGTH x = LENGTH y’
                          >- (NTAC 2 (dxrule length_in_cross_list)
                              >> simp[])
                          (* Induct on x *)
                          >> NTAC 3 (pop_assum mp_tac)
                          >> SPEC_ALL_TAC
                          >> Induct_on ‘x’
                          >- (Cases_on ‘y’ >> simp[])
                          >> rpt gen_tac
                          >> Cases_on ‘y’
                          >- simp[]
                          >> simp[]
                          >> NTAC 3 disch_tac
                          (* If n is zero, contradiction. So break down n. *)
  >> Cases_on ‘n’
  >- gvs[]
              (* Instantiate the inductive hypothesis with the appropriate values *)
              >> qpat_x_assum ‘∀n y. _ ⇒ _ ⇒ _ ⇒ _ ∧ _’
                              (qspecl_then [‘n'’, ‘t’] assume_tac)
              (* Simplify *)
              >> gvs[]
              (* Prove preconditions of inductive hypothesis *)
              >> sg ‘x ∈ cross_list (REPLICATE n' channel_dom) ∧
                     t ∈ cross_list (REPLICATE n' channel_dom)’
              >- (pop_assum kall_tac >> pop_assum kall_tac
                  >> NTAC 2 (dxrule cons_in_cross_list)
                  >> rpt (pop_assum kall_tac)
                  >> simp[])
              (* Simplify preconditions of inductive hypothesis *)
              >> gvs[]
              (* Apply the fact that the individual channels are well-formed to the head,
     so as to prove a single step of our induction *)
              >> qpat_x_assum ‘∀x y. _ ⇒ m_space _ = m_space _ ∧ _’
                              $ qspecl_then [‘h’, ‘h'’] assume_tac
              (* Prove necessary prerequisites of this fact*)
              >> sg ‘h ∈ channel_dom ∧ h' ∈ channel_dom’
              >- (NTAC 2 (dxrule cons_in_cross_list)
                  >> rpt (pop_assum kall_tac) >> simp[])
              (* Simplify prerequisites *)
              >> gvs[]
  (* Now we know that the inductive space and measurable sets are equal, and
     the individual head space and measurable sets are equal. We just need to
     use this to prove that cons-ing these together is equal.
.
     First prove the spaces are equivalent, then that the measurable sets are
     equivalent.
 *)
  >> conj_tac
  >- gvs[m_space_prod_list, cross_list_eq]
  >> simp[prod_list_def]
  >> simp[general_prod_measure_space_def]
 *)
QED


Theorem repeat_channel0_respects:
  (memoryless_channelequiv ===> (=) ===> (memoryless_channelequiv)) repeat_channel0 repeat_channel0
Proof
  simp[FUN_REL_def]
  >> rpt gen_tac
  >> simp[memoryless_channelequiv_def, wf_memoryless_channel_repeat_channel0]
QED

val (repeat_channel_def, repeat_channel_relates) = liftdef repeat_channel0_respects "repeat_channel";
