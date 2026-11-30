(* Written by Eric Hall, under the guidance of Michael Norrish *)

Theory memoryless_channel

Ancestors arithmetic extreal fundamental lifting pair pred_set real measure sigma_algebra transfer probability

Libs dep_rewrite liftLib transferLib realLib;

val _ = hide "W";

(* -------------------------------------------------------------------------- *)
(* Important definitions:                                                     *)
(*                                                                            *)
(* memoryless_channel (abstract type)                                         *)
(* wf_memoryless_channel: is memoryless channel well-formed                   *)
(* mcdomain: get domain of memoryless channel                                 *)
(* mcchannel: get channel of memoryless channel                               *)
(* mcsigma: get output sigma algebra                                          *)
(* mcevents: get set of all events in output sigma algebra                    *)
(* mccodomain: get codomain of memoryless channel (sample space of output     *)
(*             sigma algebra)                                                 *)
(* -------------------------------------------------------------------------- *)

(* TODO: change memoryless channels to a record type. *)

Definition mcdomain0_def:
  mcdomain0 (W : (α -> bool) # (β algebra) # (α -> β measure)) = FST W
End

Definition mcchannel0_def:
  mcchannel0 (W : (α -> bool) # (β algebra) # (α -> β measure)) = (SND (SND W))
End

Definition mcsigma0_def:
  mcsigma0 (W : (α -> bool) # (β algebra) # (α -> β measure)) = FST (SND W)
End

Definition mcevents0_def:
  mcevents0 (W : (α -> bool) # (β algebra) # (α -> β measure)) = SND (mcsigma0 W)
End

Definition mccodomain0_def:
  mccodomain0 (W : (α -> bool) # (β algebra) # (α -> β measure)) = FST (mcsigma0 W)
End

Definition mcprob_space0_def:
  mcprob_space0 (W : (α -> bool) # (β algebra) # (α -> β measure)) (x : α)
  = (mccodomain0 W, mcevents0 W, mcchannel0 W x)
End

(* -------------------------------------------------------------------------- *)
(* A memoryless channel                                                       *)
(* - Has a set representing the domain, of type α -> bool.                    *)
(* - Has a sigma algebra repesenting the codomain and possible events on the  *)
(*   codomain, of type β algebra                                              *)
(* - Maps each input in the domain to a probability distribution over         *)
(*   outputs, of type α -> β m_measure                                        *)
(*                                                                            *)
(* We require:                                                                *)
(* - The output distribution associated with every input in the domain is a   *)
(*   probability distribution, with respect to the codomain sigma-algebra     *)
(* - The codomain is, in fact, a sigma algebra                                *)
(*  (This is given from above iff the domain is non-empty)                    *)
(* -------------------------------------------------------------------------- *)
(* Old: (FINITE (m_space (W x)) ⇒ measurable_sets (W x) =                     *)
(* POW (m_space (W x))) ∧                                                     *)
(* -------------------------------------------------------------------------- *)
(*
Definition wf_memoryless_channel_def:
  wf_memoryless_channel (W : (α -> bool) # (β algebra) # (α -> β measure)) ⇔
    (∀x. (x ∈ mcdomain0 W) ⇒ prob_space (mccodomain0 W, mcevents0 W, (mcchannel0 W) x))
End
*)

Definition wf_memoryless_channel_def:
  wf_memoryless_channel (W : (α -> bool) # (β algebra) # (α -> β measure)) ⇔
    sigma_algebra (mcsigma0 W) ∧ ∀x. x ∈ mcdomain0 W ⇒ prob_space (mcprob_space0 W x)
End

Theorem wf_memoryless_channel_nonempty:
    ∀W. mcdomain0 W ≠ ∅ ∧ (∀x. x ∈ mcdomain0 W ⇒ prob_space (mcprob_space0 W x)) ⇒
        wf_memoryless_channel W
Proof
    rw[wf_memoryless_channel_def,GSYM MEMBER_NOT_EMPTY] >>
    pop_assum $ dxrule_then assume_tac >>
    dxrule_then assume_tac EVENTS_SIGMA_ALGEBRA >>
    gs[mcprob_space0_def,mcsigma0_def,p_space_def,m_space_def,events_def,measurable_sets_def,
        mccodomain0_def,mcevents0_def]
QED

Theorem wf_memoryless_channels_exist[local]:
  ∃x. wf_memoryless_channel x
Proof
  qexists ‘({ARB},
            ({ARB}, {{};{ARB}}) ,
            λx s. if s = {ARB} then 1 else 0)’
  >> irule wf_memoryless_channel_nonempty
  >> reverse conj_tac >- simp[mcdomain0_def]
  >> simp[mcprob_space0_def]
  (* Each output distribution is a probabilitiy distribution *)
  >> simp[]
  >> gen_tac >> strip_tac
  >> DEP_PURE_ONCE_REWRITE_TAC[prob_on_finite_set]
  >> simp[mcchannel0_def, mccodomain0_def, mcsigma0_def, mcevents0_def]
  >> rpt conj_tac
  >- simp[POW_SING]
  >- (simp[positive_def]
      >> gen_tac
      >> Cases_on ‘s’ >> gvs[])
  >- rw[prob_def, p_space_def]
  >> simp[additive_def]
  >> rpt gen_tac
  >> Cases_on ‘s’ >> simp[]
  >> REVERSE $ Cases_on ‘x' = ARB’
  >- (sg ‘x' INSERT t' ≠ {ARB}’
      >- (CCONTR_TAC >> gvs[]
          >> sg ‘x' ∈ {ARB}’
          >- ASM_SET_TAC[]
          >> gvs[])
      >> simp[]
     )     
  >> simp[]
  >> REVERSE $ Cases_on ‘t'’
  >- (Cases_on ‘x'' = ARB’
      >- (‘F’ suffices_by strip_tac >> gvs[])
      >> sg ‘ARB INSERT x'' INSERT t'' ≠ {ARB}’
      >- (simp[EXTENSION]
          >> qexists ‘x''’
          >> simp[])
      >> simp[]
     )
      >> simp[]
      >> Cases_on ‘t’ >> simp[]
      >> strip_tac
      >> ‘F’ suffices_by strip_tac
      >> sg ‘x'' = ARB’
      >- (pop_assum mp_tac
          >> rpt $ pop_assum kall_tac
          >> simp[EXTENSION]
          >> disch_then $ qspec_then ‘x''’ assume_tac
          >> gvs[])
QED

(* -------------------------------------------------------------------------- *)
(* Create new abstract type consisting of well-formed state machines          *)
(* -------------------------------------------------------------------------- *)
val tydefrec = newtypeTools.rich_new_type { tyname = "memoryless_channel",
exthm  = wf_memoryless_channels_exist,
ABS = "memoryless_channel_ABS",
REP = "memoryless_channel_REP"};

(* -------------------------------------------------------------------------- *)
(* Something used in the lifting process, not sure about the details.         *)
(*                                                                            *)
(* Tells us whether two state machines are equivalent when considered as      *)
(* their abstract counterpart: thus, non-well-formed state machines are not   *)
(* equivalent, as they cannot be considered to be their abstract counterpart  *)
(* -------------------------------------------------------------------------- *)
Definition memoryless_channelequiv_def:
  memoryless_channelequiv m1 m2 ⇔ m1 = m2 ∧ wf_memoryless_channel m2
End

(* -------------------------------------------------------------------------- *)
(* A relation which relates a well-formed representative of a state machine   *)
(* to its corresponding abstract value.                                       *)
(* -------------------------------------------------------------------------- *)
Definition memoryless_channel_AR_def:
  memoryless_channel_AR r a ⇔ wf_memoryless_channel r ∧ r = memoryless_channel_REP a
End

(* -------------------------------------------------------------------------- *)
(* Not sure what this does, copy/pasted and modified from genericGraphScript  *)
(* -------------------------------------------------------------------------- *)
Theorem memoryless_channel_relates[transfer_rule]:
  (memoryless_channel_AR ===> (=)) wf_memoryless_channel (K T)
Proof
  simp[FUN_REL_def, memoryless_channel_AR_def]
QED

(* -------------------------------------------------------------------------- *)
(* Not sure what this does, copy/pasted and modified from genericGraphScript  *)
(* -------------------------------------------------------------------------- *)
Theorem memoryless_channel_AReq_relates[transfer_rule]:
  (memoryless_channel_AR ===> memoryless_channel_AR ===> (=)) (=) (=)
Proof
  simp[memoryless_channel_AR_def, FUN_REL_def, #termP_term_REP tydefrec, #term_REP_11 tydefrec]
QED

(* -------------------------------------------------------------------------- *)
(* Not sure what this does, copy/pasted and modified from genericGraphScript  *)
(* -------------------------------------------------------------------------- *)
Theorem right_unique_memoryless_channel_AR[transfer_simp]:
  right_unique memoryless_channel_AR
Proof
  simp[right_unique_def, memoryless_channel_AR_def, #term_REP_11 tydefrec]
QED

(* -------------------------------------------------------------------------- *)
(* Not sure what this does, copy/pasted and modified from genericGraphScript  *)
(* -------------------------------------------------------------------------- *)
Theorem surj_memoryless_channel_AR[transfer_simp]:
  surj memoryless_channel_AR
Proof
  simp[surj_def, memoryless_channel_AR_def, #termP_term_REP tydefrec]
QED

(* -------------------------------------------------------------------------- *)
(* Not sure what this does, copy/pasted and modified from genericGraphScript  *)
(* -------------------------------------------------------------------------- *)
Theorem RDOM_memoryless_channel_AR[transfer_simp]:
  RDOM memoryless_channel_AR = {gr | wf_memoryless_channel gr}
Proof
  simp[relationTheory.RDOM_DEF, Once FUN_EQ_THM, memoryless_channel_AR_def, SF CONJ_ss, #termP_term_REP tydefrec] >>
  metis_tac[#termP_term_REP tydefrec, #repabs_pseudo_id tydefrec]
QED

(* -------------------------------------------------------------------------- *)
(* Not sure what this does, copy/pasted and modified from genericGraphScript  *)
(* -------------------------------------------------------------------------- *)
Theorem Qt_memoryless_channel[liftQt]:
  Qt memoryless_channelequiv memoryless_channel_ABS memoryless_channel_REP memoryless_channel_AR
Proof
  simp[Qt_alt, memoryless_channel_AR_def, #absrep_id tydefrec, memoryless_channelequiv_def, #termP_term_REP tydefrec] >>
  simp[SF CONJ_ss, #term_ABS_pseudo11 tydefrec] >>
  simp[SF CONJ_ss, FUN_EQ_THM, memoryless_channel_AR_def, #termP_term_REP tydefrec, CONJ_COMM]
  >> simp[EQ_IMP_THM, #termP_term_REP tydefrec, #absrep_id tydefrec,
          #repabs_pseudo_id tydefrec]
(* -------------------------------------------------------------------------- *)
(* The following code needed to be used when the representation type was a    *)
(* function, but now that it is no longer a function, it is no longer         *)
(* neceesary.                                                                 *)
(* -------------------------------------------------------------------------- *)
(*
  (* Because our representation type is a function, FUN_EQ_THM was accidentally
     applied to the function, breaking the old working from genericGraphScript.
     So I patch it up here by unapplying FUN_EQ_THM where it isn't needed. *)
  >> rpt gen_tac
  >> simp[GSYM FUN_EQ_THM]
  >> ‘c = (λx. memoryless_channel_REP a x) ⇔ c = memoryless_channel_REP a’ by simp[FUN_EQ_THM]
  >> simp[]
  >> pop_assum kall_tac
  (* Continue with old working *)
  >> simp[EQ_IMP_THM, #termP_term_REP tydefrec, #absrep_id tydefrec,
          #repabs_pseudo_id tydefrec]
  (* For some reason, undoing FUN_EQ_THM wasn't quite enough, although it did
     help with one direction, so I patch it up by proving this myself *)
  >> strip_tac
  >> gvs[]
  >> simp[#repabs_pseudo_id tydefrec]*)
QED

Theorem mcdomain0_respects:
  (memoryless_channelequiv ===> (=)) mcdomain0 mcdomain0
Proof
  simp[FUN_REL_def]
  >> rpt gen_tac
  >> simp[memoryless_channelequiv_def]
QED

val (mcdomain_def, mcdomain_relates) = liftdef mcdomain0_respects "mcdomain";

Theorem mcchannel0_respects:
  (memoryless_channelequiv ===> (=)) mcchannel0 mcchannel0
Proof
  simp[FUN_REL_def]
  >> rpt gen_tac
  >> simp[memoryless_channelequiv_def]
QED

val (mcchannel_def, mcchannel_relates) = liftdef mcchannel0_respects "mcchannel";

Theorem mcsigma0_respects:
  (memoryless_channelequiv ===> (=)) mcsigma0 mcsigma0
Proof
  simp[FUN_REL_def]
  >> rpt gen_tac
  >> simp[memoryless_channelequiv_def]
QED

val (mcsigma_def, mcsigma_relates) = liftdef mcsigma0_respects "mcsigma";

Theorem mcevents0_respects:
  (memoryless_channelequiv ===> (=)) mcevents0 mcevents0
Proof
  simp[FUN_REL_def]
  >> rpt gen_tac
  >> simp[memoryless_channelequiv_def]
QED

val (mcevents_def, mcevents_relates) = liftdef mcevents0_respects "mcevents";

Theorem mccodomain0_respects:
  (memoryless_channelequiv ===> (=)) mccodomain0 mccodomain0
Proof
  simp[FUN_REL_def]
  >> rpt gen_tac
  >> simp[memoryless_channelequiv_def]
QED

val (mccodomain_def, mccodomain_relates) = liftdef mccodomain0_respects "mccodomain";

Theorem mcprob_space0_respects:
  (memoryless_channelequiv ===> (=)) mcprob_space0 mcprob_space0
Proof
  simp[FUN_REL_def]
  >> rpt gen_tac
  >> simp[memoryless_channelequiv_def]
QED

val (mcprob_space_def, mcprob_space_relates) = liftdef mcprob_space0_respects "mcprob_space";

(* -------------------------------------------------------------------------- *)
(* Results to export for use in other Scripts                                 *)
(* -------------------------------------------------------------------------- *)

Theorem memoryless_channel_REP_alt:
    ∀W. memoryless_channel_REP W = (mcdomain W,mcsigma W,mcchannel W)
Proof
    simp[mcdomain_def,mcsigma_def,mcchannel_def] >>
    simp[mcdomain0_def,mcsigma0_def,mcchannel0_def]
QED

Theorem mcsigma_alt:
    ∀W. mcsigma W = (mccodomain W,mcevents W)
Proof
    simp[mcsigma_def,mccodomain_def,mcevents_def] >>
    simp[mcsigma0_def,mccodomain0_def,mcevents0_def]
QED

Theorem memoryless_channel_wf_sigma_algebra_property:
    ∀W. sigma_algebra (mcsigma W)
Proof
    rw[] >> qspec_then ‘W’ mp_tac $ GEN_ALL $ #termP_term_REP tydefrec >>
    simp[memoryless_channel_REP_alt,wf_memoryless_channel_def,mcsigma0_def]
QED

Theorem mcprob_space_alt:
    ∀W x. mcprob_space W x = (mccodomain W,mcevents W,mcchannel W x)
Proof
    simp[mcprob_space_def,mccodomain_def,mcevents_def,mcchannel_def] >>
    simp[mcprob_space0_def,mccodomain0_def,mcevents0_def,mcchannel0_def]
QED

Theorem memoryless_channel_wf_prob_space_property:
    ∀W x. x ∈ mcdomain W ⇒ prob_space (mcprob_space W x)
Proof
    rw[mcprob_space_def] >>
    qspec_then ‘W’ mp_tac $ GEN_ALL $ #termP_term_REP tydefrec >>
    simp[memoryless_channel_REP_alt,wf_memoryless_channel_def,mcsigma_alt,
        mcdomain0_def,mcsigma0_def,mccodomain0_def,mcevents0_def,mcchannel0_def]
QED

(* -------------------------------------------------------------------------- *)
(* Making Channels                                                            *)
(* -------------------------------------------------------------------------- *)

Datatype:
  erasure_bit = E_T | E_F | Erasure
End

Definition bool_to_erasure_bit_def:
  bool_to_erasure_bit b = if b then E_T else E_F
End

Definition binary_erasure_channel0_def:
  binary_erasure_channel0 (p : extreal)
  : (bool -> bool) # (erasure_bit algebra) # (bool -> erasure_bit measure) =
  ({T; F},
   (𝕌(:erasure_bit), POW (𝕌(:erasure_bit))),
   (λinput.
      ∑ (λoutput.
           if output = Erasure
           then p
           else
             if output = bool_to_erasure_bit input
             then 1 - p
             else 0)
   )
  )
End

Definition binary_symmetric_channel0_def:
  binary_symmetric_channel0 (p : extreal)
  : (bool -> bool) # (bool algebra) # (bool -> bool measure) =
  ({T;F},
   (𝕌(:bool), POW (𝕌(:bool))),
   (λinput.
      ∑ (λoutput. if output ≠ input
                  then p
                  else 1 - p
        )
   )
  )
End

(* mathcal_2 represents {T;F} *)
Theorem POW_mathcal_2:
  POW 𝟚 = {∅; {T}; {F}; {T; F}}
Proof
  simp[EXTENSION]
  >> gen_tac
  >> simp[POW_DEF, SUBSET_DEF]
  >> Cases_on ‘x’ >> simp[]
  >> Cases_on ‘x'’ >> simp[]
  >> (Cases_on ‘t’ >> simp[]
      >> Cases_on ‘x’ >> simp[]
      >> ASM_SET_TAC[])
QED

Theorem finite_mathcal_2:
  FINITE 𝟚
Proof
  simp[]
QED

Theorem UNIV_ERASURE_BIT[simp]:
  𝕌(:erasure_bit) = {E_T;E_F;Erasure}
Proof
  simp[EXTENSION]
  >> gen_tac
  >> Cases_on ‘x’ >> simp[]
QED

Theorem FINITE_UNIV_ERASURE_BIT:
  FINITE (𝕌(:erasure_bit))
Proof
  simp[]
QED

Theorem FINITE_UNIV_ERASURE_BIT_ALT:
  FINITE {E_T;E_F;Erasure}
Proof
  simp[]
QED

Theorem wf_binary_erasure_channel0:
  ∀p.
    0 ≤ p ∧ p ≤ 1 ⇒
    wf_memoryless_channel (binary_erasure_channel0 p)
Proof
  gen_tac >> strip_tac
  >> Cases_on ‘p’ >> gvs[]
  >> irule wf_memoryless_channel_nonempty
  >> reverse $ conj_tac >- simp[mcdomain0_def,binary_erasure_channel0_def]
  >> simp[mcprob_space0_def, mcdomain0_def, mcchannel0_def]
  >> gen_tac >> strip_tac
  (* Each output is a probability space *)
  >> simp[binary_erasure_channel0_def, mccodomain0_def, mcevents0_def, mcsigma0_def]
  >> simp[prob_space_def]
  >> REVERSE conj_tac             
  >- (qmatch_abbrev_tac ‘EXTREAL_SUM_IMAGE f _ = _’
      >> sg ‘(∀x. f x ≠ +∞)’
      >- (gen_tac >> simp[Abbr ‘f’] >> rw[]
          >> irule (cj 2 sub_not_infty)
          >> simp[])
      >> simp[EXTREAL_SUM_IMAGE_INSERT, DELETE_NON_ELEMENT_RWT]
      >> Q.UNABBREV_TAC ‘f’
      >> simp[]
      >> Cases_on ‘x’ >> simp[bool_to_erasure_bit_def]
     )
  >> irule finite_additivity_sufficient_for_finite_spaces2
  >> simp[m_space_def]
  >> rpt conj_tac
  >- (simp[additive_def]
      >> rpt gen_tac >> strip_tac
      >> sg ‘FINITE s ∧ FINITE t’
      >- (gvs[POW_DEF]
          >> metis_tac[SUBSET_FINITE, FINITE_UNIV_ERASURE_BIT_ALT])
      >> DEP_PURE_ONCE_REWRITE_TAC[EXTREAL_SUM_IMAGE_DISJOINT_UNION]
      >> conj_tac
      >- (simp[]
          >> disj2_tac
          >> gen_tac >> strip_tac
          >> rw[]
          >> irule (cj 2 sub_not_infty)
          >> simp[])
      >> rw[])     
  >- (simp[positive_def]
      >> gen_tac >> strip_tac
      >> irule EXTREAL_SUM_IMAGE_POS
      >> gvs[POW_DEF]
      >> REVERSE conj_tac
      >- metis_tac[SUBSET_FINITE, FINITE_UNIV_ERASURE_BIT_ALT]
      >> gen_tac >> strip_tac
      >> rw[]
      >> simp[GSYM normal_1, GSYM normal_0, extreal_sub_def]
      >> simp[REAL_SUB_LE]
     )
  >> irule POW_SIGMA_ALGEBRA
QED

Theorem wf_binary_symmetric_channel0:
  ∀p.
    0 ≤ p ∧ p ≤ 1 ⇒
    wf_memoryless_channel (binary_symmetric_channel0 p)
Proof
  gen_tac >> strip_tac
  >> Cases_on ‘p’ >> gvs[]
  >> irule wf_memoryless_channel_nonempty
  >> reverse $ conj_tac >- simp[mcdomain0_def,binary_symmetric_channel0_def]
  >> simp[mcprob_space0_def, mcchannel0_def, mcdomain0_def]
  >> gen_tac >> strip_tac
  (* Each output is a probability space *)
  >> simp[binary_symmetric_channel0_def, mccodomain0_def, mcevents0_def, mcsigma0_def]
  >> simp[prob_space_def]
  >> REVERSE conj_tac
  >- (qmatch_abbrev_tac ‘EXTREAL_SUM_IMAGE f _ = _’
      >> sg ‘(∀x. f x ≠ +∞)’
      >- (gen_tac >> simp[Abbr ‘f’] >> rw[]
          >> irule (cj 2 sub_not_infty)
          >> simp[])
      >> simp[EXTREAL_SUM_IMAGE_INSERT]
      >> simp[DELETE_NON_ELEMENT_RWT]
      >> Q.UNABBREV_TAC ‘f’
      >> simp[]
      >> rw[]
      >> simp[sub_add2]
     )
  >> irule finite_additivity_sufficient_for_finite_spaces2
  >> simp[m_space_def]
  >> rpt conj_tac         
  >- (simp[additive_def]
      >> rpt gen_tac >> strip_tac
      >> sg ‘FINITE s ∧ FINITE t’
      >- (gvs[POW_DEF]
          >> metis_tac[SUBSET_FINITE, finite_mathcal_2])
      >> DEP_PURE_ONCE_REWRITE_TAC[EXTREAL_SUM_IMAGE_DISJOINT_UNION]
      >> conj_tac
      >- (simp[]
          >> disj2_tac
          >> gen_tac >> strip_tac
          >> rw[]
          >> irule (cj 2 sub_not_infty)
          >> simp[])
      >> rw[]
      >> irule (cj 2 sub_not_infty)
      >> simp[]
     )
  >- (simp[positive_def]
      >> gen_tac >> strip_tac
      >> irule EXTREAL_SUM_IMAGE_POS
      >> gvs[POW_DEF]
      >> REVERSE conj_tac
      >- metis_tac[SUBSET_FINITE, finite_mathcal_2]
      >> gen_tac >> strip_tac
      >> rw[]
      >> simp[GSYM normal_1, GSYM normal_0, extreal_sub_def]
      >> simp[REAL_SUB_LE]
     )
  >> irule POW_SIGMA_ALGEBRA
QED

(* I attempted to lift binary_erasure_channel0 and binary_symmetric_channel0,
but they are only well-formed if 0 ≤ p ≤ 1, and I don't know how to deal with that
Theorem binary_erasure_channel0_respects:
  ((=) ===> memoryless_channelequiv) binary_erasure_channel0 binary_erasure_channel0
Proof
  simp[FUN_REL_def]
  >> rpt gen_tac
  >> simp[probequiv_def, memoryless_channelequiv_def, wf_binary_erasure_channel0]
QED

val (binary_erasure_channel_def, binary_erasure_channel_relates)
= liftdef binary_erasure_channel0_respects "binary_erasure_channel";

val (binary_symmetric_channel_def, binary_symmetric_channel_relates)
= liftdef binary_symmetric_channel0_respects "binary_symmetric_channel";
*)

Definition binary_erasure_channel_def:
  binary_erasure_channel p = memoryless_channel_ABS (binary_erasure_channel0 p)
End

Definition binary_symmetric_channel_def:
  binary_symmetric_channel p = memoryless_channel_ABS (binary_symmetric_channel0 p)
End
