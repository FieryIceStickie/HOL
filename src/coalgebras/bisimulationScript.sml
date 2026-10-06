(* ------------------------------------------------------------------------ *)
(*  Bisimulations defined on general labeled transition ('a->'b->'a->bool)  *)
(* ------------------------------------------------------------------------ *)
Theory bisimulation
Ancestors
  relation arithmetic
Libs
  term_tactic mp_then BasicProvers dep_rewrite


(*---------------------------------------------------------------------------*)
(*  (Strong) bisimulation                                                    *)
(*---------------------------------------------------------------------------*)

Definition BISIM_def:
  BISIM ts R = ∀p q.
    R p q ==> ∀l.
      (∀p'. ts p l p' ==> ∃q'. ts q l q' ∧ R p' q') ∧
      (∀q'. ts q l q' ==> ∃p'. ts p l p' ∧ R p' q')
End

(* (Strong) bisimilarity, see BISIM_REL_def for an alternative definition *)
CoInductive BISIM_REL :
    !p q. (!l.
            (!p'. ts p l p' ==> ?q'. ts q l q' /\ (BISIM_REL ts) p' q') /\
            (!q'. ts q l q' ==> ?p'. ts p l p' /\ (BISIM_REL ts) p' q'))
      ==> (BISIM_REL ts) p q
End

Theorem BISIM_ID :
    !ts. BISIM ts Id
Proof
    SRW_TAC[][BISIM_def]
QED

Theorem BISIM_INV :
    !ts R. BISIM ts R ==> BISIM ts (inv R)
Proof
    SRW_TAC[][BISIM_def, inv_DEF] >> METIS_TAC []
QED

Theorem BISIM_O :
    !ts R R'. BISIM ts R /\ BISIM ts R' ==> BISIM ts (R' O R)
Proof
    rpt STRIP_TAC
 >> PURE_ONCE_REWRITE_TAC [BISIM_def]
 >> SRW_TAC[][O_DEF]
 >> METIS_TAC[BISIM_def]
QED

Theorem BISIM_RUNION :
    !ts R R'. BISIM ts R /\ BISIM ts R' ==> BISIM ts (R RUNION R')
Proof
    rpt GEN_TAC
 >> PURE_ONCE_REWRITE_TAC [BISIM_def]
 >> SRW_TAC[][RUNION]
 >> METIS_TAC[]
QED

Theorem BISIM_REL_IS_BISIM :
    !ts. BISIM ts (BISIM_REL ts)
Proof
    PURE_ONCE_REWRITE_TAC [BISIM_def]
 >> rpt GEN_TAC >> DISCH_TAC
 >> Q.SPEC_TAC (`l`, `l`)
 >> PURE_ONCE_REWRITE_TAC [GSYM BISIM_REL_cases]
 >> ASM_REWRITE_TAC []
QED

(* (Strong) bisimilarity, the original definition *)
Theorem BISIM_REL_def :
    !ts. BISIM_REL ts = \p q. ?R. BISIM ts R /\ R p q
Proof
    SRW_TAC[][FUN_EQ_THM]
 >> EQ_TAC
 >| [ (* goal 1 (of 2) *)
      DISCH_TAC >> Q.EXISTS_TAC `BISIM_REL ts` \\
      ASM_REWRITE_TAC [BISIM_REL_IS_BISIM],
      (* goal 2 (of 2) *)
      Q.SPEC_TAC (`q`, `q`) \\
      Q.SPEC_TAC (`p`, `p`) \\
      HO_MATCH_MP_TAC BISIM_REL_coind \\ (* co-induction used here! *)
      PROVE_TAC [BISIM_def] ]
QED

Theorem BISIM_REL_sym:
  symmetric (BISIM_REL ts)
Proof
  SRW_TAC[][symmetric_def, BISIM_REL_def]
  >> METIS_TAC[BISIM_INV, inv_DEF]
QED

Theorem BISIM_REL_IS_EQUIV_REL :
    !ts. equivalence (BISIM_REL ts)
Proof
    SRW_TAC[][equivalence_def]
 >- (SRW_TAC[][reflexive_def, BISIM_REL_def] \\
     Q.EXISTS_TAC `Id` \\
     REWRITE_TAC [BISIM_ID])
 >- (SRW_TAC[][symmetric_def, BISIM_REL_def] \\
     SRW_TAC[][EQ_IMP_THM] \\
     Q.EXISTS_TAC `SC R` \\
     FULL_SIMP_TAC (srw_ss ()) [BISIM_def, SC_DEF] \\
     METIS_TAC[])
 >- (SRW_TAC[][transitive_def, BISIM_REL_def] \\
     Q.EXISTS_TAC `R' O R` \\
     METIS_TAC [O_DEF, BISIM_O])
QED

Theorem BISIM_REL_EQUIV_rules =
  BISIM_REL_IS_EQUIV_REL
  |> SIMP_RULE bool_ss
     [equivalence_def, reflexive_def, symmetric_def, transitive_def];

Theorem BISIM_REL_ts:
  ∀ts.
  (∀p q l p'. BISIM_REL ts p q ∧ ts p l p'
    ==> ∃q'. ts q l q' ∧ BISIM_REL ts p' q') ∧
  (∀p q l q'. BISIM_REL ts p q ∧ ts q l q'
    ==> ∃p'. ts p l p' ∧ BISIM_REL ts p' q')
Proof
  SRW_TAC[][BISIM_REL_def]
  >> METIS_TAC[BISIM_def]
QED

Theorem BISIM_REL_strong_thm:
  ∀ts.
  BISIM_REL ts p0 q0 <=> ∃R. R p0 q0 ∧
    (∀p q. R p q ⇒
      ∀l. (∀p'. ts p l p' ⇒ ∃q'. ts q l q' ∧ (R p' q' ∨ BISIM_REL ts p' q')) ∧
           (∀q'. ts q l q' ⇒ ∃p'. ts p l p' ∧ (R p' q' ∨ BISIM_REL ts p' q')))
Proof
  SRW_TAC[][EQ_IMP_THM]
  >- (Q.EXISTS_TAC `BISIM_REL ts`
      >> SRW_TAC[][BISIM_REL_def, BISIM_def]
      >> METIS_TAC[])
  >> SRW_TAC[][BISIM_REL_def, BISIM_def]
  >> Q.EXISTS_TAC `λp q. R p q ∨ BISIM_REL ts p q`
  >> METIS_TAC[BISIM_REL_def, BISIM_def]
QED

Theorem BISIM_REL_strong_coind:
  ∀ts R.
    (∀p q. R p q ⇒
      ∀l. (∀p'. ts p l p' ⇒ ∃q'. ts q l q' ∧ (R p' q' ∨ BISIM_REL ts p' q')) ∧
           (∀q'. ts q l q' ⇒ ∃p'. ts p l p' ∧ (R p' q' ∨ BISIM_REL ts p' q')))
  ==> ∀p0 q0. R p0 q0 ==> BISIM_REL ts p0 q0
Proof
  SRW_TAC[][EQ_IMP_THM] >> SRW_TAC[][Once BISIM_REL_strong_thm]
  >> Q.EXISTS_TAC `R` >> SRW_TAC[][]
  >> METIS_TAC[]
QED

Theorem BISIM_REL_sym_thm:
  ∀ts R.
  BISIM_REL ts p0 q0 <=> ∃R. symmetric R ∧ R p0 q0 ∧
    (∀p q. R p q ⇒ ∀l p'. ts p l p' ⇒ ∃q'. ts q l q' ∧ R p' q')
Proof
  SRW_TAC[][EQ_IMP_THM, symmetric_def, BISIM_REL_def]
  >| [Q.EXISTS_TAC `λp q. R p q ∨ R q p`, SRW_TAC[][]]
  >> METIS_TAC[BISIM_INV, BISIM_def]
QED

Theorem BISIM_REL_sym_coind:
  ∀ts R. symmetric R ∧
    (∀p q. R p q ⇒ ∀l p'. ts p l p' ⇒ ∃q'. ts q l q' ∧ R p' q')
  ==> ∀p0 q0. R p0 q0 ==> BISIM_REL ts p0 q0
Proof
  SRW_TAC[][EQ_IMP_THM] >> SRW_TAC[][Once BISIM_REL_sym_thm]
  >> Q.EXISTS_TAC `R` >> SRW_TAC[][]
  >> METIS_TAC[]
QED

Theorem BISIM_REL_sym_strong_thm:
  ∀ts R.
  BISIM_REL ts p0 q0 <=> ∃R. symmetric R ∧ R p0 q0 ∧
    (∀p q. R p q ⇒ ∀l p'. ts p l p'
      ==> ∃q'. ts q l q' ∧ (R p' q' ∨ BISIM_REL ts p' q'))
Proof
  SRW_TAC[][EQ_IMP_THM]
  >- METIS_TAC[BISIM_REL_sym_thm]
  >> PURE_ONCE_REWRITE_TAC[BISIM_REL_strong_thm]
  >> Q.EXISTS_TAC `λp q. R p q ∨ R q p`
  >> METIS_TAC[symmetric_def, BISIM_REL_EQUIV_rules]
QED

Theorem BISIM_REL_sym_strong_coind:
  ∀ts R. symmetric R ∧
    (∀p q. R p q ==> ∀l p'. ts p l p'
      ==> ∃q'. ts q l q' ∧ (R p' q' ∨ BISIM_REL ts p' q'))
  ==> ∀p0 q0. R p0 q0 ==> BISIM_REL ts p0 q0
Proof
  SRW_TAC[][EQ_IMP_THM] >> SRW_TAC[][Once BISIM_REL_sym_strong_thm]
  >> Q.EXISTS_TAC `R` >> SRW_TAC[][]
  >> METIS_TAC[]
QED

(*---------------------------------------------------------------------------*)
(*  Weak bisimulation                                                        *)
(*---------------------------------------------------------------------------*)

(* Empty transition: zero or more invisible actions *)
val ETS_def = new_definition ("ETS_def", (* was: EPS *)
  ``ETS ts tau = RTC (\x y. ts x tau y)``);

(* Weak transition *)
val WTS_def = new_definition ("WTS_def",
  ``WTS ts tau =
     \p l q. ?p' q'. (ETS ts tau) p p' /\ ts p' l q' /\ (ETS ts tau) q' q``);

(* Weak bisimulation *)
val WBISIM_def = new_definition ("WBISIM_def",
  ``WBISIM ts tau R =
     !p q. R p q ==>
          (!l. l <> tau ==>
            (!p'. ts p l p' ==> ?q'. (WTS ts tau) q l q' /\ R p' q') /\
            (!q'. ts q l q' ==> ?p'. (WTS ts tau) p l p' /\ R p' q')) /\
          (!p'. ts p tau p' ==> ?q'. (ETS ts tau) q   q' /\ R p' q') /\
          (!q'. ts q tau q' ==> ?p'. (ETS ts tau) p   p' /\ R p' q')``);

(* Weak bisimilarity, see WBISIM_REL_def for an alternative definition *)
CoInductive WBISIM_REL :
  !p q.
    (!l. l <> tau ==>
      (!p'. ts p l p' ==> ?q'. WTS ts tau q l q' /\ WBISIM_REL ts tau p' q') /\
      (!q'. ts q l q' ==> ?p'. WTS ts tau p l p' /\ WBISIM_REL ts tau p' q')) /\
    (!p'. ts p tau p' ==> ?q'. ETS ts tau q   q' /\ WBISIM_REL ts tau p' q') /\
    (!q'. ts q tau q' ==> ?p'. ETS ts tau p   p' /\ WBISIM_REL ts tau p' q')
   ==>
    WBISIM_REL ts tau p q
End

Theorem TS_IMP_ETS :
    !ts tau p q. ts p tau q ==> (ETS ts tau) p q
Proof
    SRW_TAC[][ETS_def]
 >> MATCH_MP_TAC RTC_SINGLE
 >> BETA_TAC >> ASM_REWRITE_TAC []
QED

Theorem ETS_REFL :
    !ts tau p. (ETS ts tau) p p
Proof
    SRW_TAC[][ETS_def, RTC_REFL]
QED

Theorem TS_IMP_WTS :
    !ts tau p l q. ts p l q ==> WTS ts tau p l q
Proof
    SRW_TAC[][WTS_def]
 >> Q.EXISTS_TAC `p`
 >> Q.EXISTS_TAC `q`
 >> ASM_REWRITE_TAC [ETS_REFL]
QED

Theorem ETS_TRANS :
    !ts tau x y z. (ETS ts tau) x y /\ (ETS ts tau) y z
               ==> (ETS ts tau) x z
Proof
    SRW_TAC[][ETS_def]
 >> MATCH_MP_TAC (REWRITE_RULE [transitive_def] RTC_TRANSITIVE)
 >> Q.EXISTS_TAC `y`
 >> ASM_REWRITE_TAC []
QED

Theorem ETS_CASES:
  ∀ts tau p p'. ETS ts tau p p' <=> p = p' ∨ ∃u. ts p tau u ∧ ETS ts tau u p'
Proof
  SRW_TAC[][ETS_def, Once RTC_CASES1]
QED

Theorem ETS_INDUCT[rule_induction]:
  ∀ts tau P. (∀p. P p p) ∧ (
    (∀p p' q. ts p tau p' ∧ P p' q ⇒ P p q) ∨
    (∀p q' q. P p q' ∧ ts q' tau q ⇒ P p q)
  ) ⇒ ∀p0 q0. ETS ts tau p0 q0 ⇒ P p0 q0
Proof
    STRIP_TAC >> STRIP_TAC >> GEN_TAC >> STRIP_TAC
 >> REWRITE_TAC [ETS_def]
 >| [HO_MATCH_MP_TAC RTC_INDUCT, HO_MATCH_MP_TAC RTC_INDUCT_RIGHT1]
 >> METIS_TAC []
QED

Theorem lemma1[local]:
    !R. (!p q.   ts p tau q ==> R p q) /\
        (!p.     R p p) /\
        (!p q r. R p q /\ R q r ==> R p r)
    ==> !p q. (ETS ts tau) p q ==> R p q
Proof
    GEN_TAC >> STRIP_TAC
 >> REWRITE_TAC [ETS_def]
 >> HO_MATCH_MP_TAC RTC_INDUCT
 >> METIS_TAC []
QED

Theorem ETS_WTS_ETS :
    !ts tau p p1 l p2 p'.
        (ETS ts tau) p p1 /\ (WTS ts tau) p1 l p2 /\ (ETS ts tau) p2 p'
    ==> (WTS ts tau) p l p'
Proof
    SRW_TAC[][WTS_def]
 >> Q.EXISTS_TAC `p''`
 >> Q.EXISTS_TAC `q'`
 >> ASM_REWRITE_TAC []
 >> METIS_TAC [ETS_TRANS]
QED

Theorem WBISIM_INV :
    !ts tau R. WBISIM ts tau R ==> WBISIM ts tau (inv R)
Proof
    SRW_TAC[][WBISIM_def, inv_DEF] >> METIS_TAC []
QED

Theorem lemma2[local]:
  !p p'. (ETS ts tau) p p' ==>
         !R q. WBISIM ts tau R /\ R p q ==> ?q'. (ETS ts tau) q q' /\ R p' q'
Proof
    HO_MATCH_MP_TAC lemma1
 >> SRW_TAC[][]
 >| [ (* goal 1 (of 3) *)
      FULL_SIMP_TAC (srw_ss()) [WBISIM_def] \\
      RES_TAC >> Q.EXISTS_TAC `q'` >> ASM_REWRITE_TAC [],
      (* goal 2 (of 3) *)
      FULL_SIMP_TAC (srw_ss()) [WBISIM_def] \\
      RES_TAC >> Q.EXISTS_TAC `q` \\
      ASM_REWRITE_TAC [ETS_def, RTC_REFL],
      (* goal 3 (of 3) *)
     `?q'. ETS ts tau q q' /\ R p' q'` by PROVE_TAC [] \\
     `?q''. ETS ts tau q' q'' /\ R p'' q''` by PROVE_TAC [] \\
      Q.EXISTS_TAC `q''` >> ASM_REWRITE_TAC [] \\
      FULL_SIMP_TAC (srw_ss()) [ETS_def] \\
      MATCH_MP_TAC (REWRITE_RULE [transitive_def] RTC_TRANSITIVE) \\
      Q.EXISTS_TAC `q'` >> ASM_REWRITE_TAC [] ]
QED

Theorem lemma2'[local]:
    !q q'. (ETS ts tau) q q' ==>
           !R p. WBISIM ts tau R /\ R p q ==>
                 ?p'. (ETS ts tau) p p' /\ R p' q'
Proof
    rpt STRIP_TAC
 >> MP_TAC (Q.SPECL [`q`, `q'`] lemma2) >> SRW_TAC[][]
 >> POP_ASSUM (MP_TAC o (REWRITE_RULE [inv_DEF]) o (Q.SPECL [`inv R`, `p`]))
 >> IMP_RES_TAC WBISIM_INV
 >> SRW_TAC[][]
QED

(* p ==> p1 -l-> p2 ==> p'
   R     R       R      R
   q ==> q1 =l=> q2 ==> q'
 *)
Theorem lemma3[local]:
    !p l p'. (WTS ts tau) p l p' /\ l <> tau ==>
             !R q. WBISIM ts tau R /\ R p q ==>
                   ?q'. (WTS ts tau) q l q' /\ R p' q'
Proof
    rpt STRIP_TAC
 >> `?p1 p2. (ETS ts tau) p p1 /\ ts p1 l p2 /\ (ETS ts tau) p2 p'`
        by PROVE_TAC [WTS_def]
 >> `?q1. (ETS ts tau) q q1 /\ R p1 q1` by PROVE_TAC [lemma2]
 >> `?q2. (WTS ts tau) q1 l q2 /\ R p2 q2` by PROVE_TAC [WBISIM_def]
 >> `?q'. (ETS ts tau) q2 q' /\ R p' q'` by PROVE_TAC [lemma2]
 >> Q.EXISTS_TAC `q'` >> ASM_REWRITE_TAC []
 >> MATCH_MP_TAC ETS_WTS_ETS
 >> Q.EXISTS_TAC `q1`
 >> Q.EXISTS_TAC `q2`
 >> ASM_REWRITE_TAC []
QED

Theorem lemma3'[local]:
    !q l q'. (WTS ts tau) q l q' /\ l <> tau ==>
             !R p. WBISIM ts tau R /\ R p q ==>
                   ?p'. (WTS ts tau) p l p' /\ R p' q'
Proof
    rpt STRIP_TAC
 >> MP_TAC (Q.SPECL [`q`, `l`, `q'`] lemma3) >> SRW_TAC[][]
 >> POP_ASSUM (MP_TAC o (REWRITE_RULE [inv_DEF]) o (Q.SPECL [`inv R`, `p`]))
 >> IMP_RES_TAC WBISIM_INV
 >> SRW_TAC[][]
QED

Theorem WBISIM_ID :
    !ts tau. WBISIM ts tau Id
Proof
    SRW_TAC[][WBISIM_def]
 >- (MATCH_MP_TAC TS_IMP_WTS >> ASM_REWRITE_TAC [])
 >> MATCH_MP_TAC TS_IMP_ETS >> ASM_REWRITE_TAC []
QED

Theorem WBISIM_O :
    !ts tau R R'. WBISIM ts tau R /\ WBISIM ts tau R' ==>
                  WBISIM ts tau (R' O R)
Proof
    rpt STRIP_TAC
 >> PURE_ONCE_REWRITE_TAC [WBISIM_def]
 >> SRW_TAC[][O_DEF]
 >| [ METIS_TAC [WBISIM_def, lemma3],
      METIS_TAC [WBISIM_def, lemma3'],
      METIS_TAC [WBISIM_def, lemma2],
      METIS_TAC [WBISIM_def, lemma2'] ]
QED

Theorem WBISIM_RUNION :
    !ts tau R R'. WBISIM ts tau R /\ WBISIM ts tau R' ==>
                  WBISIM ts tau (R RUNION R')
Proof
    rpt GEN_TAC
 >> PURE_ONCE_REWRITE_TAC [WBISIM_def]
 >> REWRITE_TAC [RUNION] >> BETA_TAC
 >> rpt STRIP_TAC
 >> RES_TAC (* 8 sub-goals here, the same last tactic *)
 >| [ Q.EXISTS_TAC `q'`, Q.EXISTS_TAC `p'`,
      Q.EXISTS_TAC `q'`, Q.EXISTS_TAC `p'`,
      Q.EXISTS_TAC `q'`, Q.EXISTS_TAC `p'`,
      Q.EXISTS_TAC `q'`, Q.EXISTS_TAC `p'` ]
 >> ASM_REWRITE_TAC []
QED

Theorem WBISIM_REL_IS_WBISIM :
    !ts tau. WBISIM ts tau (WBISIM_REL ts tau)
Proof
    PURE_ONCE_REWRITE_TAC [WBISIM_def]
 >> rpt GEN_TAC >> DISCH_TAC
 >> PURE_ONCE_REWRITE_TAC [GSYM WBISIM_REL_cases]
 >> ASM_REWRITE_TAC []
QED

(* Weak bisimilarity, the original definition *)
Theorem WBISIM_REL_def :
    !ts tau. WBISIM_REL ts tau = \p q. ?R. WBISIM ts tau R /\ R p q
Proof
    SRW_TAC[][FUN_EQ_THM]
 >> EQ_TAC
 >| [ (* goal 1 (of 2) *)
      DISCH_TAC >> Q.EXISTS_TAC `WBISIM_REL ts tau` \\
      ASM_REWRITE_TAC [WBISIM_REL_IS_WBISIM],
      (* goal 2 (of 2) *)
      Q.SPEC_TAC (`q`, `q`) \\
      Q.SPEC_TAC (`p`, `p`) \\
      HO_MATCH_MP_TAC WBISIM_REL_coind \\ (* co-induction used here! *)
      PROVE_TAC [WBISIM_def] ]
QED

Theorem WBISIM_REL_IS_EQUIV_REL :
    !ts tau. equivalence (WBISIM_REL ts tau)
Proof
  SRW_TAC[][equivalence_def]
  >- (SRW_TAC[][reflexive_def, WBISIM_REL_def] \\
      Q.EXISTS_TAC `Id` \\
      SRW_TAC[][WBISIM_def, WBISIM_ID])
  >- (SRW_TAC[][symmetric_def, WBISIM_REL_def] \\
      SRW_TAC[][EQ_IMP_THM] \\
      Q.EXISTS_TAC `SC R` \\
      FULL_SIMP_TAC (srw_ss ()) [WBISIM_def, SC_DEF] \\
      METIS_TAC [])
  >- (SRW_TAC[][transitive_def, WBISIM_REL_def]
>> Q.EXISTS_TAC `R' O R` \\
      METIS_TAC [WBISIM_O, O_DEF])
QED

Theorem WBISIM_REL_EQUIV_rules =
  WBISIM_REL_IS_EQUIV_REL
  |> SIMP_RULE bool_ss
     [equivalence_def, reflexive_def, symmetric_def, transitive_def];

Theorem WBISIM_REL_ts:
  ∀ts tau.
  (∀p q l p'. WBISIM_REL ts tau p q ∧ ts p l p' ∧ l ≠ tau
    ==> ∃q'. WTS ts tau q l q' ∧ WBISIM_REL ts tau p' q') ∧
  (∀p q l q'. WBISIM_REL ts tau p q ∧ ts q l q' ∧ l ≠ tau
    ==> ∃p'. WTS ts tau p l p' ∧ WBISIM_REL ts tau p' q') ∧
  (∀p q p'. WBISIM_REL ts tau p q ∧ ts p tau p'
    ==> ∃q'. ETS ts tau q q' ∧ WBISIM_REL ts tau p' q') ∧
  (∀p q q'. WBISIM_REL ts tau p q ∧ ts q tau q'
    ==> ∃p'. ETS ts tau p p' ∧ WBISIM_REL ts tau p' q')
Proof
  SRW_TAC[][WBISIM_REL_def]
  >> METIS_TAC[WBISIM_def]
QED

(*---------------------------------------------------------------------------*)
(*  Relations between strong and weak bisimulations                          *)
(*---------------------------------------------------------------------------*)

Theorem BISIM_IMP_WBISIM :
    !ts tau R. BISIM ts R ==> WBISIM ts tau R
Proof
    SRW_TAC[][WBISIM_def] (* 4 goals *)
 >> IMP_RES_TAC BISIM_def
 >| [ (* goal 1 (of 4) *)
      Q.EXISTS_TAC `q'` >> ASM_REWRITE_TAC [] \\
      MATCH_MP_TAC TS_IMP_WTS,
      (* goal 2 (of 4) *)
      Q.EXISTS_TAC `p'` >> ASM_REWRITE_TAC [] \\
      MATCH_MP_TAC TS_IMP_WTS,
      (* goal 3 (of 4) *)
      Q.EXISTS_TAC `q'` >> ASM_REWRITE_TAC [] \\
      MATCH_MP_TAC TS_IMP_ETS,
      (* goal 4 (of 4) *)
      Q.EXISTS_TAC `p'` >> ASM_REWRITE_TAC [] \\
      MATCH_MP_TAC TS_IMP_ETS ]
 >> ASM_REWRITE_TAC []
QED

Theorem BISIM_REL_RSUBSET_WBISIM_REL :
    !ts tau. (BISIM_REL ts) RSUBSET (WBISIM_REL ts tau)
Proof
    SRW_TAC[][RSUBSET, BISIM_REL_def, WBISIM_REL_def]
 >> Q.EXISTS_TAC `R` >> ASM_REWRITE_TAC []
 >> MATCH_MP_TAC BISIM_IMP_WBISIM
 >> ASM_REWRITE_TAC []
QED

Theorem BISIM_REL_IMP_WBISIM_REL :
    !ts tau p q. (BISIM_REL ts) p q ==> (WBISIM_REL ts tau) p q
Proof
    REWRITE_TAC [GSYM RSUBSET, BISIM_REL_RSUBSET_WBISIM_REL]
QED

Definition BISIM_STEP_def:
  BISIM_STEP ts R = λp q.
    (∀l p'. ts p l p' ==> ∃q'. ts q l q' ∧ R p' q') ∧
    (∀l q'. ts q l q' ==> ∃p'. ts p l p' ∧ R p' q')
End

Theorem BISIM_STEP_thm:
  ∀ts R. BISIM ts R <=> R ⊆ᵣ BISIM_STEP ts R
Proof
  SRW_TAC[][BISIM_def, RSUBSET, BISIM_STEP_def] >> METIS_TAC[]
QED

Theorem BISIM_STEP_BISIM_REL:
  ∀ts. BISIM_STEP ts (BISIM_REL ts) = BISIM_REL ts
Proof
  SRW_TAC[][FUN_EQ_THM, BISIM_STEP_def, EQ_IMP_THM] >- (
    SRW_TAC[][BISIM_REL_def]
    >> Q.EXISTS_TAC `(λp q. p = x ∧ q = x') ∪ᵣ BISIM_REL ts`
    >> SRW_TAC[][RUNION, BISIM_def]
    >> METIS_TAC[BISIM_REL_ts]
  )
  >> METIS_TAC[BISIM_REL_ts]
QED

Theorem INV_BISIM_STEP[simp]:
  ∀ts R. (BISIM_STEP ts R)ᵀ = BISIM_STEP ts Rᵀ
Proof
  SRW_TAC[][BISIM_STEP_def, FUN_EQ_THM, EQ_IMP_THM]
QED

Theorem rmonotone_BISIM_STEP[simp]:
  ∀ts. rmonotone (BISIM_STEP ts)
Proof
  SRW_TAC[][rmonotone_def, BISIM_STEP_def, RSUBSET]
  >> METIS_TAC[]
QED

Theorem BISIM_STEP_MONO =
  rmonotone_BISIM_STEP
  |> Q.SPEC `ts`
  |> MATCH_MP (iffLR rmonotone_def)
  |> Q.GEN `ts`

Definition BISIM_SOUND_def:
  BISIM_SOUND ts f <=> ∀R. R ⊆ᵣ BISIM_STEP ts (f R) ==> R ⊆ᵣ BISIM_REL ts
End

Theorem BISIM_REL_UPTO_SOUND:
  ∀ts f. BISIM_SOUND ts f ∧ rextensive f ==>
  (BISIM_REL ts p q <=> ∃R. R p q ∧ R ⊆ᵣ BISIM_STEP ts (f R))
Proof
  SRW_TAC[][EQ_IMP_THM, rextensive_def]
  >- METIS_TAC[BISIM_STEP_MONO, BISIM_STEP_BISIM_REL]
  >> METIS_TAC[RSUBSET, BISIM_SOUND_def]
QED

Definition BISIM_COMPAT_def:
  BISIM_COMPAT ts f <=>
    rmonotone f ∧
    ∀R. f (BISIM_STEP ts R) ⊆ᵣ BISIM_STEP ts (f R)
End

Theorem BISIM_COMPAT_SOUND:
  ∀ts f. BISIM_COMPAT ts f ==> BISIM_SOUND ts f
Proof
  SRW_TAC[][BISIM_COMPAT_def, BISIM_SOUND_def, BISIM_REL_def, BISIM_STEP_thm]
  >> SRW_TAC[][RSUBSET]
  >> Q.EXISTS_TAC `λp q. ∃n. FUNPOW f n R p q` >> reverse (SRW_TAC[][])
  >- (Q.EXISTS_TAC `0` >> SRW_TAC[][])
  >> FIRST_X_ASSUM MP_TAC
  >> Q.SPEC_TAC (`y`, `y`) >> Q.SPEC_TAC (`x`, `x`)
  >> HO_MATCH_MP_TAC $ iffLR RSUBSET >> SRW_TAC[][SF ETA_ss]
  >> HO_MATCH_MP_TAC RSUBSET_TRANS
  >> Q.EXISTS_TAC `BISIM_STEP ts (FUNPOW f (SUC n) R)` >> reverse (SRW_TAC[][])
  >- (HO_MATCH_MP_TAC BISIM_STEP_MONO >> SRW_TAC[][RSUBSET] >> METIS_TAC[])
  >> Induct_on `n` >> gvs[FUNPOW_SUC] (* TODO: Figure out how to induct *)
  >> irule RSUBSET_TRANS
  >> first_x_assum $ irule_at (Pos last)
  >> gvs[rmonotone_def] 
QED

Theorem BISIM_COMPAT_o:
  ∀ts f g. BISIM_COMPAT ts f ∧ BISIM_COMPAT ts g ==> BISIM_COMPAT ts (f o g)
Proof
  SRW_TAC[][BISIM_COMPAT_def, rmonotone_o, rmonotone_def]
  >> METIS_TAC[RSUBSET_TRANS]
QED

Theorem BISIM_REL_UPTO_COMPAT_thm:
  ∀ts f R p q.
    BISIM_COMPAT ts f ∧
    R p q ∧ R ⊆ᵣ BISIM_STEP ts (f R)
  ==> BISIM_REL ts p q
Proof
  SRW_TAC[][] >> METIS_TAC[BISIM_COMPAT_SOUND, BISIM_SOUND_def, RSUBSET]
QED

Theorem BISIM_REL_UPTO_CONTAINS_COMPAT_thm:
  ∀ts f g R p q.
    (∀R. f R ⊆ᵣ g R) ∧ BISIM_COMPAT ts g ∧
    R p q ∧ R ⊆ᵣ BISIM_STEP ts (f R)
  ==> BISIM_REL ts p q
Proof
  SRW_TAC[][]
  >> HO_MATCH_MP_TAC BISIM_REL_UPTO_COMPAT_thm
  >> METIS_TAC[BISIM_STEP_MONO, RSUBSET_TRANS]
QED

Theorem BISIM_REL_UPTO_COMPAT_coind:
  ∀ts f R. BISIM_COMPAT ts f ∧ R ⊆ᵣ BISIM_STEP ts (f R)
    ==> ∀p0 q0. R p0 q0 ==> BISIM_REL ts p0 q0
Proof
  METIS_TAC[BISIM_REL_UPTO_COMPAT_thm]
QED

Theorem BISIM_REL_UPTO_CONTAINS_COMPAT_coind:
  ∀ts f g R. (∀R. f R ⊆ᵣ g R) ∧ BISIM_COMPAT ts g ∧ R ⊆ᵣ BISIM_STEP ts (f R)
    ==> ∀p0 q0. R p0 q0 ==> BISIM_REL ts p0 q0
Proof
  METIS_TAC[BISIM_REL_UPTO_CONTAINS_COMPAT_thm]
QED

Theorem BISIM_COMPAT_I[simp]:
  ∀ts. BISIM_COMPAT ts I
Proof
  SRW_TAC[][BISIM_COMPAT_def, rmonotone_def, RSUBSET_REFL]
QED

Theorem BISIM_COMPAT_strong[simp]:
  ∀ts. BISIM_COMPAT ts (λR. R ∪ᵣ BISIM_REL ts)
Proof
  SRW_TAC[][BISIM_COMPAT_def]
  >- SRW_TAC[][rmonotone_def, RSUBSET_RUNION, RUNION_RSUBSET, RSUBSET_REFL]
  >> SRW_TAC[][Once $ GSYM BISIM_STEP_BISIM_REL]
  >> SRW_TAC[][RUNION_RSUBSET]
  >> HO_MATCH_MP_TAC BISIM_STEP_MONO
  >> SRW_TAC[][RSUBSET_RUNION, RSUBSET_REFL]
QED

Theorem rpreserves_symmetric_STRONG[simp]:
  ∀ts. rpreserves symmetric (λR. R ∪ᵣ BISIM_REL ts)
Proof
  SRW_TAC[][rpreserves_def, symmetric_def, RUNION]
  >> METIS_TAC[BISIM_REL_sym, symmetric_def]
QED

Theorem BISIM_COMPAT_SC[simp]:
  ∀ts. BISIM_COMPAT ts SC
Proof
  SRW_TAC[][BISIM_COMPAT_def, SC_THM, RUNION_RSUBSET, INV_RSUBSET]
  >> HO_MATCH_MP_TAC BISIM_STEP_MONO
  >> SRW_TAC[][RSUBSET_RUNION, RSUBSET_REFL]
QED

Theorem BISIM_COMPAT_RC[simp]:
  ∀ts. BISIM_COMPAT ts RC
Proof
  SRW_TAC[][BISIM_COMPAT_def, RC_OR_Id, RUNION_RSUBSET]
  >- (HO_MATCH_MP_TAC BISIM_STEP_MONO >> SRW_TAC[][RSUBSET_RUNION, RSUBSET_REFL])
  >> SRW_TAC[][RSUBSET, BISIM_STEP_def, RUNION]
  >> METIS_TAC[]
QED

Theorem BISIM_COMPAT_TC[simp]:
  ∀ts. BISIM_COMPAT ts TC
Proof
  SRW_TAC[][BISIM_COMPAT_def]
  >> HO_MATCH_MP_TAC TC_INDUCT_RSUBSET_LEFT >> SRW_TAC[][]
  >- (HO_MATCH_MP_TAC BISIM_STEP_MONO >> SRW_TAC[][RSUBSET, TC_SUBSET])
  >> SRW_TAC[][RSUBSET, O_DEF, BISIM_STEP_def]
  >> METIS_TAC[TC_RULES]
QED

Theorem BISIM_COMPAT_EQC[simp]:
  ∀ts. BISIM_COMPAT ts EQC
Proof
  SRW_TAC[][EQC_THM, BISIM_COMPAT_o]
QED

Definition BISIM_EXT_def:
  BISIM_EXT ts = λR. BISIM_REL ts ∘ᵣ R ∘ᵣ BISIM_REL ts
End

Theorem BISIM_EXT_thm:
  BISIM_EXT ts R p q <=> ∃p' q'.
    BISIM_REL ts p p' ∧ R p' q' ∧ BISIM_REL ts q' q
Proof
  SRW_TAC[][BISIM_EXT_def, O_DEF]
  >> METIS_TAC[]
QED

Theorem rpreserves_symmetric_BISIM_EXT[simp]:
  ∀ts. rpreserves symmetric (BISIM_EXT ts)
Proof
  SRW_TAC[][BISIM_EXT_thm, rpreserves_def, symmetric_def]
  >> METIS_TAC[BISIM_REL_sym, symmetric_def]
QED

Theorem BISIM_EXT_RSUBSET_EQC_STRONG:
  ∀ts R. BISIM_EXT ts R ⊆ᵣ EQC (R ∪ᵣ BISIM_REL ts)
Proof
  SRW_TAC[][BISIM_EXT_thm, RSUBSET]
  >> HO_MATCH_MP_TAC EQC_TRANS
  >> Q.EXISTS_TAC `p'` >> SRW_TAC[][]
  >- METIS_TAC[EQC_R, RUNION]
  >> HO_MATCH_MP_TAC EQC_TRANS
  >- METIS_TAC[EQC_R, RUNION]
QED

Theorem BISIM_COMPAT_EQC_STRONG:
  ∀ts. BISIM_COMPAT ts (λR. EQC (R ∪ᵣ BISIM_REL ts))
Proof
  `(f o g) x = f (g x)` by SRW_TAC[][]
  >> METIS_TAC[BISIM_COMPAT_o, BISIM_COMPAT_EQC, BISIM_COMPAT_strong]
QED

Definition SIM_STEP_def:
  SIM_STEP ts R = λp q. ∀l p'. ts p l p' ==> ∃q'. ts q l q' ∧ R p' q'
End

Theorem BISIM_STEP_SIM_STEP:
  ∀ts R. symmetric R ==> BISIM_STEP ts R = (SIM_STEP ts R) ∩ᵣ (SIM_STEP ts R)ᵀ
Proof
  SRW_TAC[][BISIM_STEP_def, SIM_STEP_def, symmetric_def, RINTER, FUN_EQ_THM, SC_DEF]
  >> METIS_TAC[]
QED

Theorem SIM_STEP_IMP_BISIM_STEP:
  ∀ts f R. symmetric R ∧ rpreserves symmetric f ∧ R ⊆ᵣ SIM_STEP ts (f R)
    ==> R ⊆ᵣ BISIM_STEP ts (f R)
Proof
  SRW_TAC[][BISIM_STEP_SIM_STEP, rpreserves_def, RSUBSET_RINTER,
            GSYM INV_RSUBSET, symmetric_inv_identity]
QED

Theorem BISIM_REL_UPTO_COMPAT_sym_thm:
  ∀ts f R p q.
    BISIM_COMPAT ts f ∧ rpreserves symmetric f ∧
    symmetric R ∧ R p q ∧ R ⊆ᵣ SIM_STEP ts (f R)
    ==> BISIM_REL ts p q
Proof
  METIS_TAC[BISIM_REL_UPTO_COMPAT_thm, SIM_STEP_IMP_BISIM_STEP]
QED

Theorem BISIM_REL_UPTO_CONTAINS_COMPAT_sym_thm:
  ∀ts f g R p q.
    (∀R. f R ⊆ᵣ g R) ∧ BISIM_COMPAT ts g ∧ rpreserves symmetric f ∧
    symmetric R ∧ R p q ∧ R ⊆ᵣ SIM_STEP ts (f R)
    ==> BISIM_REL ts p q
Proof
  METIS_TAC[BISIM_REL_UPTO_CONTAINS_COMPAT_thm, SIM_STEP_IMP_BISIM_STEP]
QED

Theorem BISIM_REL_UPTO_COMPAT_sym_coind:
  ∀ts f R.
    BISIM_COMPAT ts f ∧ rpreserves symmetric f ∧
    symmetric R ∧ R ⊆ᵣ SIM_STEP ts (f R)
    ==> ∀p0 q0. R p0 q0 ==> BISIM_REL ts p0 q0
Proof
  METIS_TAC[BISIM_REL_UPTO_COMPAT_sym_thm]
QED

Theorem BISIM_REL_UPTO_CONTAINS_COMPAT_sym_coind:
  ∀ts f g R.
    (∀R. f R ⊆ᵣ g R) ∧ BISIM_COMPAT ts g ∧ rpreserves symmetric f ∧
    symmetric R ∧ R ⊆ᵣ SIM_STEP ts (f R)
    ==> ∀p0 q0. R p0 q0 ==> BISIM_REL ts p0 q0
Proof
  METIS_TAC[BISIM_REL_UPTO_CONTAINS_COMPAT_sym_thm]
QED
