From Stdlib Require Import List FunctionalExtensionality Relations.
From Common Require Import ListLemmas.
From LFSumProd Require Export Definitions.

(* Properties *)

(* Renaming kinds *)
Lemma ren_Ki_Pi : forall xi T K,
  ren_Ki xi (KiPi T K) = KiPi (ren_Ty xi T) (ren_Ki (upRen_Tm_Tm xi) K).
Proof.
  intros. unfold ren_Ki. simpl. rewrite <- rinstInst'_Ty. f_equal. apply ext_Ki. intros [|n]; asolve.
Qed.

Lemma rt1n_append :
  forall X R (S T U: X), (clos_refl_trans_1n X R S T) /\ (R T U) -> (clos_refl_trans_1n X R S U).
Proof.
  intros. destruct H. generalize dependent U.
  induction H; intros.
  - econstructor.
    + eassumption.
    + apply rt1n_refl.
  - econstructor.
    + eassumption.
    + apply IHclos_refl_trans_1n. assumption.
Qed.

Definition tyeval_append := rt1n_append Ty ty_eval_step.

Lemma eval_refl :
  (forall T, T ==>ty T) /\ (forall t, t ==>tm t).
Proof.
  apply Ty_Tm_mutind2; intros; constructor; try assumption;
  apply Forall_Forall2_diag; assumption.
Qed.

Definition tyeval_refl := proj1 eval_refl.

Definition tmeval_refl := proj2 eval_refl.

(* Type equality *)
Lemma tyeq_sym :
  forall S T, S ===ty T -> T ===ty S.
Proof. intros. apply clos_rst1n_sym. assumption. Qed.

Lemma tyeq_trans :
  forall S T U, (S ===ty U) /\ (U ===ty T) -> S ===ty T.
Proof.
  intros. destruct H as [H1 H2].
  eapply clos_rst1n_trans; eassumption.
Qed.

(* Renaming *)
Lemma tm_lookup_tmshift : forall Gamma x,
  tm_lookup (map tmshift_decl Gamma) x = option_map (ren_Ty Datatypes.S) (tm_lookup Gamma x).
Proof.
  intros Gamma. induction Gamma as [|[K|T] Gamma' IH]; intros [|x]; asolve.
Qed.

Lemma ty_lookup_tmshift : forall Gamma X,
  ty_lookup (map tmshift_decl Gamma) X = option_map (ren_Ki Datatypes.S) (ty_lookup Gamma X).
Proof.
  intros Gamma. induction Gamma as [|[K|T] Gamma' IH]; intros [|x]; asolve.
Qed.

Lemma tm_lookup_up_push : forall Gamma Gamma' xi T,
  (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi x) = Some (ren_Ty xi S)) ->
  forall x S,
    tm_lookup (Gamma ,: T) x = Some S ->
    tm_lookup (Gamma' ,: {ren_Ty xi T}) (upRen_Tm_Tm xi x) = Some (ren_Ty (upRen_Tm_Tm xi) S).
Proof.
  intros Gamma Gamma' xi T Hxi x S Hx.
  destruct x as [|x'].
  - inversion Hx; subst. asolve.
  - simpl in Hx. rewrite tm_lookup_tmshift in Hx.
    destruct (tm_lookup Gamma x') as [S1|] eqn:EqG; try discriminate.
    inversion Hx. asolve.
    rewrite tm_lookup_tmshift. rewrite (Hxi x' S1 EqG). simpl. asolve.
Qed.

Lemma ty_lookup_up_push : forall Gamma Gamma' xi T,
  (forall X K, ty_lookup Gamma X = Some K -> ty_lookup Gamma' X = Some (ren_Ki xi K)) ->
  forall X K,
    ty_lookup (Gamma ,: T) X = Some K ->
    ty_lookup (Gamma' ,: {ren_Ty xi T}) X = Some (ren_Ki (upRen_Tm_Tm xi) K).
Proof.
  intros Gamma Gamma' xi T Hxi X K HX.
  simpl in HX. rewrite ty_lookup_tmshift in HX.
  destruct (ty_lookup Gamma X) as [K1|] eqn:EqG; try discriminate.
  inversion HX. simpl. rewrite ty_lookup_tmshift. rewrite (Hxi X K1 EqG).
  asolve.
Qed.

Lemma ren_eval :
  (forall t1 t2,
   t1 ==>tm t2 ->
   forall xi,
   (ren_Tm xi t1) ==>tm (ren_Tm xi t2))
  /\
  (forall T1 T2,
   T1 ==>ty T2 ->
   forall xi,
   (ren_Ty xi T1) ==>ty (ren_Ty xi T2)).
Proof.
  apply tm_ty_eval_step_mutind2; intros; asolve.
  - constructor.
  - constructor.
  - constructor.
    + apply H.
    + apply H0.
  - constructor.
    + apply H.
    + apply H0.
  - subst t'. eapply TMST_Red.
    + apply H.
    + apply H0.
    + unfold tm_tm_betared. asolve.
      apply ext_Tm. intros. destruct x; asolve.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
  - constructor. apply H0.
  - eapply TMST_ProjTuple.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - constructor. apply H0.
  - constructor.
    + apply H0.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
  - eapply TMST_CaseInj.
    + apply H0.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - constructor.
  - constructor.
  - constructor.
    + apply H.
    + apply H0.
  - constructor.
    + apply H.
    + apply H0.
  - constructor.
    + apply H.
    + apply H0.
  - subst S. eapply TST_Red.
    + apply H.
    + apply H0.
    + unfold ty_tm_betared. asolve.
      apply ext_Ty. intros. destruct x; asolve.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
Qed.

Definition ren_tmeval := proj1 ren_eval.

Definition ren_tyeval := proj2 ren_eval.

Lemma ren_tyeq : forall T1 T2,
  T1 ===ty T2 ->
  forall xi,
  (ren_Ty xi T1) ===ty (ren_Ty xi T2).
Proof.
  intros T1 T2 H. induction H; intros; asolve.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply ren_tyeval; eassumption.
    + apply IHclos_refl_sym_trans_1n.
Qed.

Lemma ren_kieval : forall K J,
  K ==>ki J ->
  forall xi, ren_Ki xi K ==>ki ren_Ki xi J.
Proof.
  intros K J H. induction H; intros xi.
  - unfold ren_Ki. simpl. apply KST_Star.
  - rewrite ren_Ki_Pi. rewrite ren_Ki_Pi.
    apply KST_Pi.
    + apply ren_tyeval. assumption.
    + apply IHki_eval_step.
Qed.

Lemma ren_kieq : forall K J,
  K ===ki J ->
  forall xi, ren_Ki xi K ===ki ren_Ki xi J.
Proof.
  intros K J H. induction H; intros xi.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply ren_kieval; eassumption.
    + apply IHclos_refl_sym_trans_1n.
Qed.

Lemma ren_typing :
  (forall Gamma T K,
   <[[ Gamma |-- T \in K ]]> ->
   forall Gamma' xi,
   (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi x) = Some (ren_Ty xi S)) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' X = Some (ren_Ki xi J)) ->
   <[[ Gamma' |-- {ren_Ty xi T} \in {ren_Ki xi K} ]]>)
  /\
  (forall Gamma t T,
   <[ Gamma |-- t \in T ]> ->
   forall Gamma' xi,
   (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi x) = Some (ren_Ty xi S)) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' X = Some (ren_Ki xi J)) ->
   <[ Gamma' |-- {ren_Tm xi t} \in {ren_Ty xi T} ]>)
  /\
  (forall Gamma K,
   wf_kind Gamma K ->
   forall Gamma' xi,
   (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi x) = Some (ren_Ty xi S)) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' X = Some (ren_Ki xi J)) ->
   wf_kind Gamma' (ren_Ki xi K)).
Proof.
  apply has_kind_has_type_wf_kind_mutind2; intros.
  - apply K_Var. apply H1. assumption.
  - subst GammaS. eapply K_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push. assumption.
      * apply ty_lookup_up_push. assumption.
  - subst GammaS. rewrite ren_Ki_Pi. eapply K_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push. assumption.
      * apply ty_lookup_up_push. assumption.
  - subst K'.
    assert (HS' : <[[ Gamma' |-- {ren_Ty xi S} \in {KiPi (ren_Ty xi T) (ren_Ki (upRen_Tm_Tm xi) K)} ]]>).
    { rewrite <- ren_Ki_Pi. apply H; assumption. }
    cbn [ren_Ty]. eapply K_App.
    + eassumption.
    + apply H0; assumption.
    + unfold ki_tm_betared, ren_Ki. asolve. apply ext_Ki.
      intros. destruct x; try reflexivity.
      * symmetry. apply rinstInst'_Tm.
  - eapply K_Conv.
    + apply H0; assumption.
    + apply ren_kieq. assumption.
    + apply H1; assumption.
  - apply K_Prod.
    eapply Forall_map_l; try eassumption.
    intros x [_ IH]. apply IH; assumption.
  - apply K_Sum.
    eapply Forall_map_l; try eassumption.
    intros x [_ IH]. apply IH; assumption.
  - apply K_Unit.
  - apply T_Var. apply H0. assumption.
  - subst GammaS. eapply T_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H1.
      * apply tm_lookup_up_push. assumption.
      * apply ty_lookup_up_push. assumption.
  - subst S'. eapply T_App.
    + apply H; assumption.
    + apply H0; assumption.
    + change (ren_Ty xi (ty_tm_betared S t2)
        = ty_tm_betared (ren_Ty (upRen_Tm_Tm xi) S) (ren_Tm xi t2)).
      unfold ty_tm_betared. asolve.
  - eapply T_Conv.
    + apply H0; assumption.
    + apply ren_tyeq. assumption.
    + apply H1; assumption.
  - apply T_Tuple.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH; assumption.
  - eapply T_Proj.
    + apply H0; assumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - eapply T_Inj.
    + apply H0; assumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
    + apply H1; assumption.
  - eapply T_Case.
    + simpl in H0. apply H0; assumption.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH].
      replace <{{ {ren_Ty xi y} -> {ren_Ty xi S} }}> with (ren_Ty xi <{{ y -> S }}>) by asolve.
      apply IH; assumption.
    + apply H2; assumption.
  - apply T_Unit.
  - unfold ren_Ki. simpl. apply WfK_Star.
  - subst GammaS. rewrite ren_Ki_Pi. eapply WfK_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H1.
      * apply tm_lookup_up_push. assumption.
      * apply ty_lookup_up_push. assumption.
Qed.

Definition ren_kinding := proj1 ren_typing.

Definition ren_has_type := proj1 (proj2 ren_typing).

Definition ren_wf_kind := proj2 (proj2 ren_typing).

Lemma append_tm_decl_kinding : forall Gamma T K S,
  <[[ Gamma |-- T \in K ]]> ->
  <[[ Gamma ,: S |-- {ren_Ty Datatypes.S T} \in {ren_Ki Datatypes.S K} ]]>.
Proof.
  intros Gamma T K S H.
  eapply ren_kinding.
  - eassumption.
  - intros y T' Hy. simpl. rewrite tm_lookup_tmshift. rewrite Hy. reflexivity.
  - intros X J HX. simpl. rewrite ty_lookup_tmshift. rewrite HX. reflexivity.
Qed.

(* Substitution *)

Lemma subst_ty_tm_betared : forall T v sigma,
  subst_Ty sigma (ty_tm_betared T v) =
  ty_tm_betared (subst_Ty (up_Tm_Tm sigma) T) (subst_Tm sigma v).
Proof.
  intros. unfold ty_tm_betared. asolve.
  apply ext_Ty. intros [|n]; asolve.
Qed.

Lemma subst_eval :
  (forall t1 t2,
   t1 ==>tm t2 ->
   forall sigma,
   (subst_Tm sigma t1) ==>tm (subst_Tm sigma t2))
  /\
  (forall T1 T2,
   T1 ==>ty T2 ->
   forall sigma,
   (subst_Ty sigma T1) ==>ty (subst_Ty sigma T2)).
Proof.
  apply tm_ty_eval_step_mutind2; intros; asolve; try (constructor; auto; fail); try apply tmeval_refl.
  - subst t'. eapply TMST_Red.
    + apply H.
    + apply H0.
    + unfold tm_tm_betared. asolve.
      apply ext_Tm. intros [|n]; asolve.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
  - eapply TMST_ProjTuple.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - constructor.
    + apply H0.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
  - eapply TMST_CaseInj.
    + apply H0.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - subst S. eapply TST_Red.
    + apply H.
    + apply H0.
    + apply subst_ty_tm_betared.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
Qed.

Definition subst_tmeval := proj1 subst_eval.

Definition subst_tyeval := proj2 subst_eval.

Lemma subst_tyeq : forall T1 T2,
  T1 ===ty T2 ->
  forall sigma,
  (subst_Ty sigma T1) ===ty (subst_Ty sigma T2).
Proof.
  intros T1 T2 H. induction H as [T | T1 T2 T3 H H0 IH]; intros.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left|right]; apply subst_tyeval; eassumption.
    + apply IH.
Qed.

Lemma subst_kieval : forall K J,
  K ==>ki J ->
  forall sigma, subst_Ki sigma K ==>ki subst_Ki sigma J.
Proof.
  intros K J H. induction H; intros sigma.
  - simpl. apply KST_Star.
  - simpl. apply KST_Pi.
    + apply subst_tyeval. assumption.
    + apply IHki_eval_step.
Qed.

Lemma subst_kieq : forall K J,
  K ===ki J ->
  forall sigma, subst_Ki sigma K ===ki subst_Ki sigma J.
Proof.
  intros K J H. induction H as [K | K1 K2 K3 H H0 IH]; intros sigma.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply subst_kieval; eassumption.
    + apply IH.
Qed.

Lemma tm_lookup_subst_push : forall Gamma Gamma' sigma T,
  (forall x S, tm_lookup Gamma x = Some S -> <[ Gamma' |-- {sigma x} \in {subst_Ty sigma S} ]>) ->
  forall x S,
    tm_lookup (Gamma ,: T) x = Some S ->
    <[ Gamma' ,: {subst_Ty sigma T} |-- {up_Tm_Tm sigma x} \in {subst_Ty (up_Tm_Tm sigma) S} ]>.
Proof.
  intros Gamma Gamma' sigma T Hsig x S Hx.
  destruct x as [|x'].
  - inversion Hx; subst. asolve. apply T_Var. asolve.
  - simpl in Hx. rewrite tm_lookup_tmshift in Hx.
    destruct (tm_lookup Gamma x') as [S1|] eqn:EqG; try discriminate.
    inversion Hx; subst.
    replace (subst_Ty (up_Tm_Tm sigma) (ren_Ty Datatypes.S S1)) with (ren_Ty Datatypes.S (subst_Ty sigma S1)) by asolve.
    simpl.
    eapply ren_has_type.
    + apply Hsig. eassumption.
    + intros y T' Hy. simpl. rewrite tm_lookup_tmshift. rewrite Hy. reflexivity.
    + intros X K HX. simpl. rewrite ty_lookup_tmshift. rewrite HX. reflexivity.
Qed.

Lemma ty_lookup_subst_push : forall Gamma Gamma' sigma T,
  (forall X K, ty_lookup Gamma X = Some K -> ty_lookup Gamma' X = Some (subst_Ki sigma K)) ->
  forall X K,
    ty_lookup (Gamma ,: T) X = Some K ->
    ty_lookup (Gamma' ,: {subst_Ty sigma T}) X = Some (subst_Ki (up_Tm_Tm sigma) K).
Proof.
  intros Gamma Gamma' sigma T Hsig X K HX.
  simpl in HX. rewrite ty_lookup_tmshift in HX.
  destruct (ty_lookup Gamma X) as [K1|] eqn:EqG; try discriminate.
  inversion HX; subst.
  simpl. rewrite ty_lookup_tmshift. rewrite (Hsig X K1 EqG).
  simpl. f_equal. symmetry. unfold ren_Ki. asolve. apply ext_Ki. intros n. asolve. apply rinstInst'_Tm.
Qed.

Lemma subst_typing :
  (forall Gamma T K,
   <[[ Gamma |-- T \in K ]]> ->
   forall Gamma' sigma,
   (forall x S, tm_lookup Gamma x = Some S -> <[ Gamma' |-- {sigma x} \in {subst_Ty sigma S} ]>) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' X = Some (subst_Ki sigma J)) ->
   <[[ Gamma' |-- {subst_Ty sigma T} \in {subst_Ki sigma K} ]]>)
  /\
  (forall Gamma t T,
   <[ Gamma |-- t \in T ]> ->
   forall Gamma' sigma,
   (forall x S, tm_lookup Gamma x = Some S -> <[ Gamma' |-- {sigma x} \in {subst_Ty sigma S} ]>) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' X = Some (subst_Ki sigma J)) ->
   <[ Gamma' |-- {subst_Tm sigma t} \in {subst_Ty sigma T} ]>)
  /\
  (forall Gamma K,
   wf_kind Gamma K ->
   forall Gamma' sigma,
   (forall x S, tm_lookup Gamma x = Some S -> <[ Gamma' |-- {sigma x} \in {subst_Ty sigma S} ]>) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' X = Some (subst_Ki sigma J)) ->
   wf_kind Gamma' (subst_Ki sigma K)).
Proof.
  apply has_kind_has_type_wf_kind_mutind2; intros; simpl.
  - apply K_Var. apply H1. assumption.
  - subst GammaS. eapply K_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push. assumption.
      * apply ty_lookup_subst_push. assumption.
  - subst GammaS. simpl. eapply K_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push. assumption.
      * apply ty_lookup_subst_push. assumption.
  - subst K'. eapply K_App.
    + apply H; assumption.
    + apply H0; assumption.
    + change (subst_Ki sigma (ki_tm_betared K t)
        = ki_tm_betared (subst_Ki (up_Tm_Tm sigma) K) (subst_Tm sigma t)).
      unfold ki_tm_betared. asolve.
      apply ext_Ki. intros [|n]; asolve.
  - eapply K_Conv.
    + apply H0; assumption.
    + apply subst_kieq. assumption.
    + apply H1; assumption.
  - apply K_Prod.
    eapply Forall_map_l; try eassumption.
    intros x [_ IH]. apply IH; assumption.
  - apply K_Sum.
    eapply Forall_map_l; try eassumption.
    intros x [_ IH]. apply IH; assumption.
  - apply K_Unit.
  - apply H0. assumption.
  - subst GammaS. eapply T_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H1.
      * apply tm_lookup_subst_push. assumption.
      * apply ty_lookup_subst_push. assumption.
  - subst S'. eapply T_App.
    + apply H; assumption.
    + apply H0; assumption.
    + apply subst_ty_tm_betared.
  - eapply T_Conv.
    + apply H0; assumption.
    + apply subst_tyeq. assumption.
    + apply H1; assumption.
  - apply T_Tuple.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH; assumption.
  - eapply T_Proj.
    + apply H0; assumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - eapply T_Inj.
    + apply H0; assumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
    + apply H1; assumption.
  - eapply T_Case.
    + simpl in H0. apply H0; assumption.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH].
      replace <{{ {subst_Ty sigma y} -> {subst_Ty sigma S} }}> with (subst_Ty sigma <{{ y -> S }}>) by asolve.
      apply IH; assumption.
    + apply H2; assumption.
  - apply T_Unit.
  - simpl. apply WfK_Star.
  - subst GammaS. simpl. eapply WfK_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H1.
      * apply tm_lookup_subst_push. assumption.
      * apply ty_lookup_subst_push. assumption.
Qed.

Definition subst_kinding := proj1 subst_typing.

Definition subst_has_type := proj1 (proj2 subst_typing).

(* Shifting type variables *)
Lemma tyshift_ren :
  (forall T zeta, tyshift_Ty (ren_Ty zeta T) = ren_Ty zeta (tyshift_Ty T)) /\
  (forall t zeta, tyshift_Tm (ren_Tm zeta t) = ren_Tm zeta (tyshift_Tm t)).
Proof.
  apply Ty_Tm_mutind2; intros; asolve; f_equal; auto;
  rewrite !map_map; apply map_ext_Forall;
  eapply Forall_impl; try eassumption; intros; auto.
Qed.

Definition tyshift_ren_Ty := proj1 tyshift_ren.

Definition tyshift_ren_Tm := proj2 tyshift_ren.

Lemma tyshift_up : forall sigma n,
  tyshift_Tm (up_Tm_Tm sigma n) = up_Tm_Tm (fun m => tyshift_Tm (sigma m)) n.
Proof.
  intros. destruct n; asolve. apply tyshift_ren_Tm.
Qed.

Lemma tyshift_subst :
  (forall T sigma,
     tyshift_Ty (subst_Ty sigma T) = subst_Ty (fun n => tyshift_Tm (sigma n)) (tyshift_Ty T)) /\
  (forall t sigma,
     tyshift_Tm (subst_Tm sigma t) = subst_Tm (fun n => tyshift_Tm (sigma n)) (tyshift_Tm t)).
Proof.
  apply Ty_Tm_mutind2; intros; asolve; f_equal; auto;
  try (rewrite !map_map; apply map_ext_Forall;
       eapply Forall_impl; try eassumption; intros; auto; fail).
  - rewrite H0. apply ext_Ty. apply tyshift_up.
  - rewrite H0. apply ext_Ty. apply tyshift_up.
  - rewrite H0. apply ext_Tm. apply tyshift_up.
Qed.

Definition tyshift_subst_Ty := proj1 tyshift_subst.

Definition tyshift_subst_Tm := proj2 tyshift_subst.

Lemma tyshift_subst_Ki : forall K sigma,
  tyshift_Ki (subst_Ki sigma K) = subst_Ki (fun n => tyshift_Tm (sigma n)) (tyshift_Ki K).
Proof.
  intros K. induction K as [|T K IH]; intros sigma; simpl.
  - reflexivity.
  - rewrite tyshift_subst_Ty. rewrite IH. f_equal. apply ext_Ki. apply tyshift_up.
Qed.

Lemma tyshift_eval :
  (forall t1 t2,
   t1 ==>tm t2 ->
   (tyshift_Tm t1) ==>tm (tyshift_Tm t2))
  /\
  (forall T1 T2,
   T1 ==>ty T2 ->
   (tyshift_Ty T1) ==>ty (tyshift_Ty T2)).
Proof.
  apply tm_ty_eval_step_mutind2; intros; asolve; try (constructor; auto; fail).
  - subst t'. eapply TMST_Red.
    + apply H.
    + apply H0.
    + unfold tm_tm_betared. rewrite tyshift_subst_Tm.
      apply ext_Tm. intros [|n]; asolve.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
  - eapply TMST_ProjTuple.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - constructor.
    + apply H0.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
  - eapply TMST_CaseInj.
    + apply H0.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - subst S. eapply TST_Red.
    + apply H.
    + apply H0.
    + unfold ty_tm_betared. rewrite tyshift_subst_Ty.
      apply ext_Ty. intros [|n]; asolve.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
Qed.

Definition tyshift_tmeval := proj1 tyshift_eval.

Definition tyshift_tyeval := proj2 tyshift_eval.

Lemma tyshift_tyeq : forall T1 T2,
  T1 ===ty T2 ->
  (tyshift_Ty T1) ===ty (tyshift_Ty T2).
Proof.
  intros T1 T2 H. induction H as [T | T1 T2 T3 H H0 IH]; intros.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply tyshift_tyeval; eassumption.
    + apply IH.
Qed.

Lemma tyshift_kieval : forall K J,
  K ==>ki J ->
  tyshift_Ki K ==>ki tyshift_Ki J.
Proof.
  intros K J H. induction H; simpl.
  - apply KST_Star.
  - apply KST_Pi.
    + apply tyshift_tyeval. assumption.
    + apply IHki_eval_step.
Qed.

Lemma tyshift_kieq : forall K J,
  K ===ki J ->
  tyshift_Ki K ===ki tyshift_Ki J.
Proof.
  intros K J H. induction H as [T | T1 T2 T3 H H0 IH].
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply tyshift_kieval; eassumption.
    + apply IH.
Qed.

Lemma tm_lookup_tyshift_push : forall Gamma Gamma' T,
  (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' x = Some (tyshift_Ty S)) ->
  forall x S,
    tm_lookup (Gamma ,: T) x = Some S ->
    tm_lookup (Gamma' ,: {tyshift_Ty T}) x = Some (tyshift_Ty S).
Proof.
  intros Gamma Gamma' T Hsh x S Hx.
  destruct x as [|x'].
  - inversion Hx; subst. asolve. rewrite tyshift_ren_Ty. reflexivity.
  - simpl in Hx. rewrite tm_lookup_tmshift in Hx.
    destruct (tm_lookup Gamma x') as [S1|] eqn:EqG; try discriminate.
    inversion Hx. simpl. rewrite tm_lookup_tmshift.
    rewrite (Hsh x' S1 EqG). rewrite tyshift_ren_Ty. reflexivity.
Qed.

Lemma ty_lookup_tyshift_push : forall Gamma Gamma' T,
  (forall X K, ty_lookup Gamma X = Some K -> ty_lookup Gamma' (Datatypes.S X) = Some (tyshift_Ki K)) ->
  forall X K,
    ty_lookup (Gamma ,: T) X = Some K ->
    ty_lookup (Gamma' ,: {tyshift_Ty T}) (Datatypes.S X) = Some (tyshift_Ki K).
Proof.
  intros Gamma Gamma' T Hsh X K HX.
  simpl in HX. rewrite ty_lookup_tmshift in HX.
  destruct (ty_lookup Gamma X) as [K1|] eqn:EqG; try discriminate.
  inversion HX; subst.
  simpl. rewrite ty_lookup_tmshift. rewrite (Hsh X K1 EqG).
  unfold ren_Ki. rewrite tyshift_subst_Ki. reflexivity.
Qed.

Lemma tyshift_typing :
  (forall Gamma T K,
   <[[ Gamma |-- T \in K ]]> ->
   forall Gamma',
   (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' x = Some (tyshift_Ty S)) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' (Datatypes.S X) = Some (tyshift_Ki J)) ->
   <[[ Gamma' |-- {tyshift_Ty T} \in {tyshift_Ki K} ]]>)
  /\
  (forall Gamma t T,
   <[ Gamma |-- t \in T ]> ->
   forall Gamma',
   (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' x = Some (tyshift_Ty S)) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' (Datatypes.S X) = Some (tyshift_Ki J)) ->
   <[ Gamma' |-- {tyshift_Tm t} \in {tyshift_Ty T} ]>)
  /\
  (forall Gamma K,
   wf_kind Gamma K ->
   forall Gamma',
   (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' x = Some (tyshift_Ty S)) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' (Datatypes.S X) = Some (tyshift_Ki J)) ->
   wf_kind Gamma' (tyshift_Ki K)).
Proof.
  apply has_kind_has_type_wf_kind_mutind2; intros; simpl.
  - apply K_Var. apply H1. assumption.
  - subst GammaS. eapply K_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_tyshift_push. assumption.
      * apply ty_lookup_tyshift_push. assumption.
  - subst GammaS. eapply K_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_tyshift_push. assumption.
      * apply ty_lookup_tyshift_push. assumption.
  - subst K'. eapply K_App.
    + apply H; assumption.
    + apply H0; assumption.
    + unfold ki_tm_betared. rewrite tyshift_subst_Ki.
      apply ext_Ki. intros [|n]; asolve.
  - eapply K_Conv.
    + apply H0; assumption.
    + apply tyshift_kieq. assumption.
    + apply H1; assumption.
  - apply K_Prod.
    eapply Forall_map_l; try eassumption.
    intros x [_ IH]. apply IH; assumption.
  - apply K_Sum.
    eapply Forall_map_l; try eassumption.
    intros x [_ IH]. apply IH; assumption.
  - apply K_Unit.
  - apply T_Var. apply H0. assumption.
  - subst GammaS. eapply T_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H1.
      * apply tm_lookup_tyshift_push. assumption.
      * apply ty_lookup_tyshift_push. assumption.
  - subst S'. eapply T_App.
    + apply H; assumption.
    + apply H0; assumption.
    + unfold ty_tm_betared. rewrite tyshift_subst_Ty.
      apply ext_Ty. intros [|n]; asolve.
  - eapply T_Conv.
    + apply H0; assumption.
    + apply tyshift_tyeq. assumption.
    + apply H1; assumption.
  - apply T_Tuple.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH; assumption.
  - eapply T_Proj.
    + apply H0; assumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - eapply T_Inj.
    + apply H0; assumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
    + apply H1; assumption.
  - eapply T_Case.
    + simpl in H0. apply H0; assumption.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH].
      replace <{{ {tyshift_Ty y} -> {tyshift_Ty S} }}> with (tyshift_Ty <{{ y -> S }}>) by (simpl; rewrite tyshift_ren_Ty; reflexivity).
      apply IH; assumption.
    + apply H2; assumption.
  - apply T_Unit.
  - apply WfK_Star.
  - subst GammaS. eapply WfK_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H1.
      * apply tm_lookup_tyshift_push. assumption.
      * apply ty_lookup_tyshift_push. assumption.
Qed.

Definition tyshift_kinding := proj1 tyshift_typing.

Definition tyshift_has_type := proj1 (proj2 tyshift_typing).

Definition tyshift_wf_kind := proj2 (proj2 tyshift_typing).

Lemma tm_lookup_tyshift : forall Gamma x,
  tm_lookup (map tyshift_decl Gamma) x = option_map tyshift_Ty (tm_lookup Gamma x).
Proof.
  intros Gamma. induction Gamma as [|[K|T] Gamma' IH]; intros [|x]; asolve.
Qed.

Lemma ty_lookup_tyshift : forall Gamma X,
  ty_lookup (map tyshift_decl Gamma) X = option_map tyshift_Ki (ty_lookup Gamma X).
Proof.
  intros Gamma. induction Gamma as [|[K|T] Gamma' IH]; intros [|x]; asolve.
Qed.

(* Regularity *)
Lemma wf_ctx_tm_lookup : forall Gamma,
  wf_ctx Gamma ->
  forall x T, tm_lookup Gamma x = Some T -> <[[ Gamma |-- T \in * ]]>.
Proof.
  intros Gamma H. induction H; intros x U Hx.
  - discriminate Hx.
  - simpl in Hx. rewrite tm_lookup_tyshift in Hx.
    destruct (tm_lookup Gamma x) as [S1|] eqn:EqG; try discriminate.
    inversion Hx; subst.
    change <{| * |}> with (tyshift_Ki KiStar).
    eapply tyshift_kinding.
    + eapply IHwf_ctx. eassumption.
    + intros y S2 Hy. simpl. rewrite tm_lookup_tyshift. rewrite Hy. reflexivity.
    + intros X J HX. simpl. rewrite ty_lookup_tyshift. rewrite HX. reflexivity.
  - change <{| * |}> with (ren_Ki Datatypes.S KiStar).
    destruct x as [|x'].
    + inversion Hx; subst.
      apply append_tm_decl_kinding. assumption.
    + simpl in Hx. rewrite tm_lookup_tmshift in Hx.
      destruct (tm_lookup Gamma x') as [S1|] eqn:EqG; try discriminate.
      inversion Hx; subst.
      apply append_tm_decl_kinding. eapply IHwf_ctx. eassumption.
Qed.

Lemma kinding_pi_form : forall Gamma T S K,
  <[[ Gamma |-- ||:T, S \in K ]]> ->
  <[[ Gamma |-- T \in * ]]> /\
  <[[ Gamma ,: T |-- S \in * ]]>.
Proof.
  intros Gamma T S K H.
  remember <{{||:T,S}}> as Ty0.
  generalize dependent HeqTy0.
  induction H; try discriminate; intros.
  - inversion HeqTy0; subst. split; assumption.
  - apply IHhas_kind. assumption.
Qed.

Lemma kinding_prod_form : forall Gamma Ts K,
  <[[ Gamma |-- Prod Ts \in K ]]> ->
  Forall (fun T => <[[ Gamma |-- T \in * ]]>) Ts.
Proof.
  intros Gamma Ts K H.
  remember <{{Prod Ts}}> as Ty0.
  generalize dependent HeqTy0.
  induction H; try discriminate; intros.
  - apply IHhas_kind. assumption.
  - inversion HeqTy0; subst. assumption.
Qed.

Lemma kinding_sum_form : forall Gamma Ts K,
  <[[ Gamma |-- Sum Ts \in K ]]> ->
  Forall (fun T => <[[ Gamma |-- T \in * ]]>) Ts.
Proof.
  intros Gamma Ts K H.
  remember <{{Sum Ts}}> as Ty0.
  generalize dependent HeqTy0.
  induction H; try discriminate; intros.
  - apply IHhas_kind. assumption.
  - inversion HeqTy0; subst. assumption.
Qed.

Lemma pop_lookup : forall Gamma T' v,
  <[ Gamma |-- v \in T' ]> ->
  (forall x S, tm_lookup (Gamma ,: T') x = Some S ->
   <[ Gamma |-- {scons v TmVar x} \in {subst_Ty (scons v TmVar) S} ]>) /\
  (forall X K, ty_lookup (Gamma ,: T') X = Some K ->
   ty_lookup Gamma X = Some (subst_Ki (scons v TmVar) K)).
Proof.
  intros Gamma T' v Hv. split.
  - intros [|x] S H.
    + inversion H. asolve.
    + simpl in H. rewrite tm_lookup_tmshift in H.
      destruct (tm_lookup Gamma x) eqn:E; inversion H. asolve. apply T_Var. assumption.
  - intros X K H. simpl in H. rewrite ty_lookup_tmshift in H.
    destruct (ty_lookup Gamma X); inversion H. unfold ren_Ki. asolve. asolve.
Qed.

Lemma pop_subst_kinding : forall T' Gamma S v,
  <[[ Gamma ,: T' |-- S \in * ]]> ->
  <[ Gamma |-- v \in T' ]> ->
  <[[ Gamma |-- {ty_tm_betared S v} \in * ]]>.
Proof.
  intros. apply pop_lookup in H0 as [H1 H2].
  unfold ty_tm_betared. change <{|*|}> with (subst_Ki (scons v TmVar) KiStar).
  eapply subst_kinding; eassumption.
Qed.

Lemma pop_subst_has_type : forall T' Gamma t S v,
  <[ Gamma ,: T' |-- t \in S ]> ->
  <[ Gamma |-- v \in T' ]> ->
  <[ Gamma |-- {tm_tm_betared t v} \in {ty_tm_betared S v} ]>.
Proof.
  intros. apply pop_lookup in H0 as [H1 H2].
  unfold tm_tm_betared, ty_tm_betared.
  eapply subst_has_type; eassumption.
Qed.

Lemma regularity :
  forall Gamma t T,
  <[ Gamma |-- t \in T ]> ->
  wf_ctx Gamma ->
  <[[ Gamma |-- T \in * ]]>.
Proof.
  intros Gamma t T H.
  induction H using has_type_ind2; intros HW.
  - eapply wf_ctx_tm_lookup; eassumption.
  - subst GammaS. eapply K_Pi.
    + assumption.
    + reflexivity.
    + apply IHhas_type. apply WfC_Tm; assumption.
  - pose proof (IHhas_type1 HW) as HK.
    apply kinding_pi_form in HK as [HKT HKS].
    subst S'. eapply pop_subst_kinding; eassumption.
  - assumption.
  - apply K_Prod.
    eapply Forall2_Forall_r; try eassumption.
    intros x y [_ IH]. apply IH. assumption.
  - pose proof (IHhas_type HW) as HK.
    apply kinding_prod_form in HK.
    eapply Forall_nth_error in HK; eassumption.
  - assumption.
  - assumption.
  - apply K_Unit.
Qed.

(* Confluence *)
Lemma up_tmeval : forall sigma sigma',
  (forall n, (sigma n) ==>tm (sigma' n)) ->
  forall n, (up_Tm_Tm sigma n) ==>tm (up_Tm_Tm sigma' n).
Proof.
  intros. destruct n.
  - constructor.
  - apply ren_tmeval. apply H.
Qed.

Lemma subst_tmeval_lemma :
  (forall t t',
   t ==>tm t' ->
   forall sigma sigma' : nat -> Tm,
   (forall n, (sigma n) ==>tm (sigma' n)) ->
   subst_Tm sigma t ==>tm subst_Tm sigma' t')
  /\
  (forall T T',
   T ==>ty T' ->
   forall sigma sigma' : nat -> Tm,
   (forall n, (sigma n) ==>tm (sigma' n)) ->
   subst_Ty sigma T ==>ty subst_Ty sigma' T').
Proof.
  apply tm_ty_eval_step_mutind2; intros; asolve.
  - constructor.
  - constructor.
    + apply H. assumption.
    + apply H0. apply up_tmeval. assumption.
  - constructor.
    + apply H. assumption.
    + apply H0. assumption.
  - eapply TMST_Red.
    + apply H. apply up_tmeval. eassumption.
    + apply H0. apply H3.
    + subst t'. unfold tm_tm_betared. asolve.
      apply ext_Tm. intros [|n]; asolve.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH. assumption.
  - constructor. apply H0. assumption.
  - eapply TMST_ProjTuple.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH. eassumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - constructor. apply H0. assumption.
  - constructor.
    + apply H0. assumption.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH. assumption.
  - eapply TMST_CaseInj.
    + apply H0. assumption.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH. eassumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - constructor.
  - constructor.
  - constructor.
    + apply H. assumption.
    + apply H0. apply up_tmeval. assumption.
  - constructor.
    + apply H. assumption.
    + apply H0. apply up_tmeval. assumption.
  - constructor.
    + apply H. assumption.
    + apply H0. assumption.
  - eapply TST_Red.
    + apply H. apply up_tmeval. eassumption.
    + apply H0. apply H3.
    + subst S. apply subst_ty_tm_betared.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH. assumption.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH. assumption.
Qed.

Definition tmsubst_tmeval_lemma := proj1 subst_tmeval_lemma.

Definition tysubst_tmeval_lemma := proj2 subst_tmeval_lemma.

Lemma tmtmbetared_tmeval_lemma :
  forall t1 t2 t1' t2',
    (t1 ==>tm t1') ->
    (t2 ==>tm t2') ->
    tm_tm_betared t1 t2 ==>tm tm_tm_betared t1' t2'.
Proof.
  intros. apply tmsubst_tmeval_lemma.
  - assumption.
  - intros. destruct n; simpl.
    + assumption.
    + constructor.
Qed.

Lemma tytmbetared_tyeval_lemma :
  forall T1 T2 t1 t2,
    (T1 ==>ty T2) ->
    (t1 ==>tm t2) ->
    ty_tm_betared T1 t1 ==>ty ty_tm_betared T2 t2.
Proof.
  intros. apply tysubst_tmeval_lemma.
  - assumption.
  - intros. destruct n; simpl.
    + assumption.
    + constructor.
Qed.

Lemma tmeval_tuple_inv : forall ts t',
  <{tuple ts}> ==>tm t' ->
  exists ts', t' = <{tuple ts'}> /\ Forall2 tm_eval_step ts ts'.
Proof.
  intros. inversion H; subst. exists ts'. split.
  - reflexivity.
  - assumption.
Qed.

Lemma tmeval_inj_inv : forall i t t',
  <{inj i t}> ==>tm t' ->
  exists t'', t' = <{inj i t''}> /\ (t ==>tm t'').
Proof.
  intros. inversion H; subst. exists t1'. split.
  - reflexivity.
  - assumption.
Qed.

Lemma tmeval_Forall2_diamond : forall ts ts' us,
  Forall2 (fun t t' => (t ==>tm t') /\
    (forall t3, t ==>tm t3 -> exists t4, (t' ==>tm t4) /\ (t3 ==>tm t4))) ts ts' ->
  Forall2 tm_eval_step ts us ->
  exists ws, Forall2 tm_eval_step ts' ws /\ Forall2 tm_eval_step us ws.
Proof.
  intros. eapply Forall2_confluence.
  - eassumption.
  - eassumption.
  - intros x y z [_ IH] Hz. apply IH. assumption.
Qed.

Lemma tyeval_Forall2_diamond : forall Ts Ts' Us,
  Forall2 (fun T T' => (T ==>ty T') /\
    (forall T3, T ==>ty T3 -> exists T4, (T' ==>ty T4) /\ (T3 ==>ty T4))) Ts Ts' ->
  Forall2 ty_eval_step Ts Us ->
  exists Ws, Forall2 ty_eval_step Ts' Ws /\ Forall2 ty_eval_step Us Ws.
Proof.
  intros. eapply Forall2_confluence.
  - eassumption.
  - eassumption.
  - intros x y z [_ IH] Hz. apply IH. assumption.
Qed.

Lemma confluence_single :
  (forall t1 t2,
   t1 ==>tm t2 ->
   forall t3, t1 ==>tm t3 ->
   exists t4, (t2 ==>tm t4) /\ (t3 ==>tm t4))
  /\
  (forall T1 T2,
   T1 ==>ty T2 ->
   forall T3, T1 ==>ty T3 ->
   exists T4, (T2 ==>ty T4) /\ (T3 ==>ty T4)).
Proof.
  apply tm_ty_eval_step_mutind2.
  - intros. inversion H.
    exists <{x}>. split; constructor.
  - intros. inversion H.
    exists <{unit}>. split; constructor.
  - intros T1 T2 t1 t1' HT IHT Ht IHt t3 HU.
    inversion HU; subst.
    apply IHT in H1 as [VT [IHT1 IHT2] ].
    apply IHt in H3 as [Vt [IHt1 IHt2] ].
    exists <{\:VT, Vt}>. split; constructor; assumption.
  - intros t1 t1' t2 t2' Ht1 IHt1 Ht2 IHt2 t3 HU.
    inversion HU; subst.
    + apply IHt1 in H1 as [V1 [IH11 IH12] ].
      apply IHt2 in H3 as [V2 [IH21 IH22] ].
      exists <{V1 V2}>. split; constructor; assumption.
    + inversion Ht1. subst.
      assert (HT1' : <{\:T, t0}> ==>tm <{\:T, t1'0}>).
      { constructor.
        - apply tyeval_refl.
        - assumption. }
      apply IHt1 in HT1' as [V1 [IH11 IH12] ].
      apply IHt2 in H2 as [V2 [IH21 IH22] ].
      inversion IH11. subst V1. inversion IH12. subst.
      exists (tm_tm_betared t1' V2). split.
      * eapply TMST_Red; try reflexivity; assumption.
      * apply tmtmbetared_tmeval_lemma; assumption.
  - intros T t1 t1' t2 t2' t' Ht1 IHt1 Ht2 IHt2 Heq t3 HU.
    subst t'. inversion HU; subst.
    + inversion H1; subst.
      apply IHt1 in H5 as [V1 [IH11 IH12] ].
      apply IHt2 in H3 as [V2 [IH21 IH22] ].
      exists (tm_tm_betared V1 V2). split.
      * apply tmtmbetared_tmeval_lemma; assumption.
      * eapply TMST_Red; try reflexivity; assumption.
    + apply IHt1 in H2 as [V1 [IH11 IH12] ].
      apply IHt2 in H4 as [V2 [IH21 IH22] ].
      exists (tm_tm_betared V1 V2). split;
      apply tmtmbetared_tmeval_lemma; assumption.
  - intros ts ts' HF t3 HU.
    inversion HU; subst.
    destruct (tmeval_Forall2_diamond _ _ _ HF H0) as [ws [Hws1 Hws2] ].
    exists <{tuple ws}>. split; constructor; assumption.
  - intros i t1 t1' Ht IHt t3 HU.
    inversion HU; subst.
    + apply IHt in H2 as [V [IH1 IH2] ].
      exists <{proj i V}>. split; apply TMST_Proj; assumption.
    + apply tmeval_tuple_inv in Ht as [us [Heq Hus] ]. subst t1'.
      assert (HT : <{tuple ts}> ==>tm <{tuple ts'}>).
      { constructor. assumption. }
      apply IHt in HT as [V [IH1 IH2] ].
      apply tmeval_tuple_inv in IH2 as [ws [Heq Hws] ]. subst V.
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Hws H3) as [w [Hw1 Hw2] ].
      exists w. split.
      * inversion IH1; subst. eapply TMST_ProjTuple; eassumption.
      * assumption.
  - intros i ts ts' t' HF Hnth t3 HU.
    inversion HU; subst.
    + apply tmeval_tuple_inv in H2 as [us [Heq Hus] ]. subst t1'.
      destruct (tmeval_Forall2_diamond _ _ _ HF Hus) as [ws [Hws1 Hws2] ].
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Hws1 Hnth) as [w [Hw1 Hw2] ].
      exists w. split.
      * assumption.
      * eapply TMST_ProjTuple; eassumption.
    + destruct (tmeval_Forall2_diamond _ _ _ HF H1) as [ws [Hws1 Hws2] ].
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Hws1 Hnth) as [w [Hw1 Hw2] ].
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Hws2 H3) as [w' [Hw1' Hw2'] ].
      rewrite Hw1 in Hw1'. inversion Hw1'. subst w'.
      exists w. split; assumption.
  - intros i t1 t1' Ht IHt t3 HU.
    inversion HU; subst.
    apply IHt in H2 as [V [IH1 IH2] ].
    exists <{inj i V}>. split; constructor; assumption.
  - intros t1 t1' ts ts' Ht IHt HF t3 HU.
    inversion HU; subst.
    + apply IHt in H1 as [V [IH1 IH2] ].
      destruct (tmeval_Forall2_diamond _ _ _ HF H3) as [ws [Hws1 Hws2] ].
      exists <{case V of ws}>. split; apply TMST_Case; assumption.
    + apply tmeval_inj_inv in Ht as [u [Heq Hu] ]. subst t1'.
      assert (HT : <{inj i t0}> ==>tm <{inj i t1'0}>).
      { constructor. assumption. }
      apply IHt in HT as [V [IH1 IH2] ].
      apply tmeval_inj_inv in IH2 as [w [Heq Hw] ]. subst V.
      destruct (tmeval_Forall2_diamond _ _ _ HF H2) as [ws [Hws1 Hws2] ].
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Hws2 H4) as [s [Hs1 Hs2] ].
      exists <{s w}>. split.
      * inversion IH1; subst. eapply TMST_CaseInj; eassumption.
      * apply TMST_App; assumption.
  - intros i t1 t1' ts ts' t' Ht IHt HF Hnth t3 HU.
    inversion HU; subst.
    + apply tmeval_inj_inv in H1 as [u [Heq Hu] ]. subst t1'0.
      apply IHt in Hu as [W [IH1 IH2] ].
      destruct (tmeval_Forall2_diamond _ _ _ HF H3) as [ws [Hws1 Hws2] ].
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Hws1 Hnth) as [s [Hs1 Hs2] ].
      exists <{s W}>. split.
      * apply TMST_App; assumption.
      * eapply TMST_CaseInj; eassumption.
    + apply IHt in H2 as [W [IH1 IH2] ].
      destruct (tmeval_Forall2_diamond _ _ _ HF H4) as [ws [Hws1 Hws2] ].
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Hws1 Hnth) as [s [Hs1 Hs2] ].
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Hws2 H5) as [s' [Hs1' Hs2'] ].
      rewrite Hs1 in Hs1'. inversion Hs1'. subst s'.
      exists <{s W}>. split; apply TMST_App; assumption.
  - intros. inversion H.
    exists <{{X}}>. split; constructor.
  - intros. inversion H.
    exists <{{Unit}}>. split; constructor.
  - intros T1 S1 T2 S2 HT IHT HS IHS T3 HU.
    inversion HU; subst.
    apply IHT in H1 as [VT [IHT1 IHT2] ].
    apply IHS in H3 as [VS [IHS1 IHS2] ].
    exists <{{||:VT, VS}}>. split; constructor; assumption.
  - intros T1 S1 T2 S2 HT IHT HS IHS T3 HU.
    inversion HU; subst.
    apply IHT in H1 as [VT [IHT1 IHT2] ].
    apply IHS in H3 as [VS [IHS1 IHS2] ].
    exists <{{\:VT, VS}}>. split; constructor; assumption.
  - intros T1 S1 t t' HT IHT Ht IHt T3 HU.
    inversion HU; subst.
    + apply IHT in H1 as [VT [IHT1 IHT2] ].
      apply IHt in H3 as [Vt [IHt1 IHt2] ].
      exists <{{VT Vt}}>. split; constructor; assumption.
    + assert (HT1' : <{{\:T, S0}}> ==>ty <{{\:T, S2}}>).
      { constructor.
        - apply tyeval_refl.
        - assumption. }
      apply IHT in HT1' as [V1 [IH11 IH12] ].
      inversion HT; subst.
      inversion IH11; subst.
      inversion IH12; subst.
      apply IHt in H2 as [Vt [IHt1 IHt2] ].
      exists (ty_tm_betared S3 Vt). split.
      * eapply TST_Red; [eassumption | eassumption | reflexivity].
      * apply tytmbetared_tyeval_lemma; assumption.
  - intros T S1 S2 t t' S HS IHS Ht IHt Heq T3 HU.
    subst S. inversion HU; subst.
    + inversion H1; subst.
      apply IHS in H5 as [V1 [IH11 IH12] ].
      apply IHt in H3 as [Vt [IHt1 IHt2] ].
      exists (ty_tm_betared V1 Vt). split.
      * apply tytmbetared_tyeval_lemma; assumption.
      * eapply TST_Red; [eassumption | eassumption | reflexivity].
    + apply IHS in H2 as [V1 [IH11 IH12] ].
      apply IHt in H4 as [Vt [IHt1 IHt2] ].
      exists (ty_tm_betared V1 Vt). split;
      apply tytmbetared_tyeval_lemma; assumption.
  - intros Ts Ss HF T3 HU.
    inversion HU; subst.
    destruct (tyeval_Forall2_diamond _ _ _ HF H0) as [Ws [HWs1 HWs2] ].
    exists <{{Prod Ws}}>. split; constructor; assumption.
  - intros Ts Ss HF T3 HU.
    inversion HU; subst.
    destruct (tyeval_Forall2_diamond _ _ _ HF H0) as [Ws [HWs1 HWs2] ].
    exists <{{Sum Ws}}>. split; constructor; assumption.
Qed.

Lemma confluence_multi_single_ty :
  forall T1 T2 T3,
  (T1 ==>*ty T2) /\ (T1 ==>ty T3) ->
  exists T4, (T2 ==>ty T4) /\ (T3 ==>*ty T4).
Proof.
  intros. destruct H as [HT HU].
  generalize dependent T3. induction HT as [T1 | T1 T2 T3 H HT IHHT]; intros Tf HU.
  - exists Tf. split.
    + assumption.
    + constructor.
  - destruct (proj2 confluence_single T1 T2 H Tf HU) as [V' [HV'1 HV'2] ].
    apply IHHT in HV'1 as [V0 [HV'11 HV'12 ] ].
    exists V0. split.
    + assumption.
    + econstructor; eassumption.
Qed.

Lemma tyeq_implies_confluence :
  forall T1 T2,
    (T1 ===ty T2) ->
    exists T3, (T1 ==>*ty T3) /\ (T2 ==>*ty T3).
Proof.
  intros. induction H as [T | T1 T2 T3 H H0 IH].
  - exists T. split; constructor.
  - destruct IH as [U' [IH2 IH3] ].
    destruct H.
    + exists U'. split.
      * econstructor; eassumption.
      * assumption.
    + assert (exists V, (U' ==>ty V) /\ (T1 ==>*ty V)).
      * eapply confluence_multi_single_ty. split; [apply IH2 | assumption].
      * destruct H1 as [V [HU HT3] ]. exists V. split; try assumption.
        eapply tyeval_append. split; eassumption.
Qed.

(* Inversion *)
Lemma tyeval_preserves_form_pi :
  forall T1 S1 T,
  <{{||:T1,S1}}> ==>*ty T ->
  exists T2 S2,
  T = <{{||:T2,S2}}> /\ (T1 ==>*ty T2) /\ (S1 ==>*ty S2).
Proof.
  intros. remember <{{||:T1,S1}}> as S.
  generalize dependent HeqS. generalize dependent S1. generalize dependent T1.
  induction H; intros.
  - exists T1, S1; repeat split; try assumption; apply rt1n_refl.
  - rewrite HeqS in H. inversion H; subst.
    edestruct IHclos_refl_trans_1n as [Ta [Sa [HT3 [HTa HSa] ] ] ].
    + reflexivity.
    + exists Ta, Sa. repeat split.
      * assumption.
      * econstructor; eassumption.
      * econstructor; eassumption.
Qed.

Lemma invert_tyeq_pi :
  forall T1 S1 T2 S2,
  <{{||:T1,S1}}> ===ty <{{||:T2,S2}}> ->
  (T1 ===ty T2) /\ (S1 ===ty S2).
Proof.
  intros. apply tyeq_implies_confluence in H as [U [H1 H2] ].
  apply tyeval_preserves_form_pi in H1 as [UT [US [HU [H11 H12] ] ] ].
  apply tyeval_preserves_form_pi in H2 as [VT [VS [HV [H21 H22] ] ] ].
  subst U. inversion HV. subst VT VS. clear HV. split;
  eapply tyeq_trans; split; [ | apply tyeq_sym | | apply tyeq_sym ];
  apply clos_rst_rst1n, clos_rt_clos_rst, clos_rt1n_rt; eassumption.
Qed.

Lemma context_conv_cons_kinding : forall Gamma T S S' K,
  <[[ Gamma |-- S \in * ]]> ->
  S ===ty S' ->
  <[[ Gamma ,: S |-- T \in K ]]> ->
  <[[ Gamma ,: S' |-- T \in K ]]>.
Proof.
  intros.
  replace T with (subst_Ty (fun n => TmVar n) T);
  try (rewrite <- instId'_Ty; reflexivity).
  replace K with (subst_Ki (fun n => TmVar n) K);
  try (rewrite <- instId'_Ki; reflexivity).
  eapply subst_kinding.
  - eassumption.
  - intros x S0 Hx. rewrite instId'_Ty.
    destruct x as [|x'].
    + inversion Hx; subst.
      eapply T_Conv.
      * apply T_Var. reflexivity.
      * apply ren_tyeq. apply tyeq_sym. assumption.
      * change <{| * |}> with (ren_Ki Datatypes.S KiStar).
        apply append_tm_decl_kinding. assumption.
    + apply T_Var. simpl in *. rewrite tm_lookup_tmshift in *. assumption.
  - intros X J HX. rewrite instId'_Ki.
    simpl in *. rewrite ty_lookup_tmshift in *. assumption.
Qed.

Lemma invert_typing_abs :
  forall Gamma S1 t1 T,
  <[ Gamma |-- \:S1, t1 \in T ]> ->
  forall T2 S2,
  T ===ty <{{||:T2,S2}}> ->
  <[[ Gamma |-- ||:T2,S2 \in * ]]> ->
  (S1 ===ty T2) /\ <[[ Gamma |-- S1 \in * ]]> /\
  <[ Gamma ,: S1 |-- t1 \in S2 ]>.
Proof.
  intros Gamma S1 t1 T H.
  remember <{\:S1,t1}> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros Heqt T2 S2 Heq Hall.
  - inversion Heqt; subst.
    apply invert_tyeq_pi in Heq as [HL HR].
    apply kinding_pi_form in Hall as [HallT HallS].
    repeat split.
    + assumption.
    + assumption.
    + eapply T_Conv.
      * eassumption.
      * assumption.
      * eapply context_conv_cons_kinding.
        { eassumption. }
        { apply tyeq_sym. assumption. }
        { eassumption. }
  - apply IHhas_type.
    + assumption.
    + eapply tyeq_trans; split; eassumption.
    + assumption.
Qed.

Lemma Forall2_tyeval_tyeq : forall Ss Ts Us,
  Forall2 (clos_refl_trans_1n Ty ty_eval_step) Ss Us ->
  Forall2 (clos_refl_trans_1n Ty ty_eval_step) Ts Us ->
  Forall2 ty_eq Ss Ts.
Proof.
  intros Ss Ts Us H1. generalize dependent Ts.
  induction H1; intros Ts H2.
  - inversion H2. constructor.
  - inversion H2; subst. constructor.
    + eapply tyeq_trans. split; [ | apply tyeq_sym ];
      apply clos_rst_rst1n, clos_rt_clos_rst, clos_rt1n_rt; eassumption.
    + apply IHForall2. assumption.
Qed.

Lemma tyeval_preserves_form_prod :
  forall Ss T,
  <{{Prod Ss}}> ==>*ty T ->
  exists Ts,
  T = <{{Prod Ts}}> /\ Forall2 (clos_refl_trans_1n Ty ty_eval_step) Ss Ts.
Proof.
  intros. remember <{{Prod Ss}}> as S.
  generalize dependent HeqS. generalize dependent Ss.
  induction H; intros.
  - exists Ss. split.
    + assumption.
    + apply Forall2_refl. intros. apply rt1n_refl.
  - rewrite HeqS in H. inversion H; subst.
    edestruct IHclos_refl_trans_1n as [Ts [HT HTs] ].
    + reflexivity.
    + exists Ts. split.
      * assumption.
      * eapply Forall2_trans.
        { eassumption. }
        { eassumption. }
        { intros. econstructor; eassumption. }
Qed.

Lemma invert_tyeq_prod :
  forall Ss Ts,
  <{{Prod Ss}}> ===ty <{{Prod Ts}}> ->
  Forall2 ty_eq Ss Ts.
Proof.
  intros. apply tyeq_implies_confluence in H as [U [H1 H2] ].
  apply tyeval_preserves_form_prod in H1 as [Us [HU H1'] ].
  apply tyeval_preserves_form_prod in H2 as [Vs [HV H2'] ].
  subst U. inversion HV. subst Vs. clear HV.
  eapply Forall2_tyeval_tyeq; eassumption.
Qed.

Lemma invert_typing_tuple :
  forall Gamma ts T,
  <[ Gamma |-- tuple ts \in T ]> ->
  forall Ts,
  T ===ty <{{Prod Ts}}> ->
  <[[ Gamma |-- Prod Ts \in * ]]> ->
  Forall2 (has_type Gamma) ts Ts.
Proof.
  intros Gamma ts T H.
  remember <{tuple ts}> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros Heqt Ts' Heq Hall.
  - apply IHhas_type.
    + assumption.
    + eapply tyeq_trans; split; eassumption.
    + assumption.
  - inversion Heqt; subst.
    apply invert_tyeq_prod in Heq.
    apply kinding_prod_form in Hall.
    eapply Forall2_trans.
    + eassumption.
    + apply Forall2_Forall_r_and; eassumption.
    + intros t T1 T2 Ht [HT HK]. eapply T_Conv; eassumption.
Qed.

Lemma tyeval_preserves_form_sum :
  forall Ss T,
  <{{Sum Ss}}> ==>*ty T ->
  exists Ts,
  T = <{{Sum Ts}}> /\ Forall2 (clos_refl_trans_1n Ty ty_eval_step) Ss Ts.
Proof.
  intros. remember <{{Sum Ss}}> as S.
  generalize dependent HeqS. generalize dependent Ss.
  induction H; intros.
  - exists Ss. split.
    + assumption.
    + apply Forall2_refl. intros. apply rt1n_refl.
  - rewrite HeqS in H. inversion H; subst.
    edestruct IHclos_refl_trans_1n as [Ts [HT HTs] ].
    + reflexivity.
    + exists Ts. split.
      * assumption.
      * eapply Forall2_trans.
        { eassumption. }
        { eassumption. }
        { intros. econstructor; eassumption. }
Qed.

Lemma invert_tyeq_sum :
  forall Ss Ts,
  <{{Sum Ss}}> ===ty <{{Sum Ts}}> ->
  Forall2 ty_eq Ss Ts.
Proof.
  intros. apply tyeq_implies_confluence in H as [U [H1 H2] ].
  apply tyeval_preserves_form_sum in H1 as [Us [HU H1'] ].
  apply tyeval_preserves_form_sum in H2 as [Vs [HV H2'] ].
  subst U. inversion HV. subst Vs. clear HV.
  eapply Forall2_tyeval_tyeq; eassumption.
Qed.

Lemma invert_typing_inj :
  forall Gamma i v T,
  <[ Gamma |-- inj i v \in T ]> ->
  forall Ts,
  T ===ty <{{Sum Ts}}> ->
  <[[ Gamma |-- Sum Ts \in * ]]> ->
  exists Ti, nth_error Ts i = Some Ti /\ <[ Gamma |-- v \in Ti ]>.
Proof.
  intros Gamma i v T H.
  remember <{inj i v}> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros Heqt Ts' Heq Hall.
  - apply IHhas_type.
    + assumption.
    + eapply tyeq_trans; split; eassumption.
    + assumption.
  - inversion Heqt; subst.
    apply invert_tyeq_sum in Heq.
    apply kinding_sum_form in Hall.
    destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Heq H0) as [Ti' [HTi' HT] ].
    exists Ti'. split.
    + assumption.
    + eapply T_Conv.
      * eassumption.
      * assumption.
      * eapply Forall_nth_error in Hall; eassumption.
Qed.

(* Preservation *)
Lemma step_implies_tmeval : forall t t', t --> t' -> t ==>tm t'.
Proof.
  intros t t' H. induction H.
  - eapply TMST_Red; try apply tmeval_refl. reflexivity.
  - constructor; [assumption | apply tmeval_refl].
  - constructor; [apply tmeval_refl | assumption].
  - constructor. apply Forall2_app.
    + apply Forall2_refl. apply tmeval_refl.
    + constructor.
      * assumption.
      * apply Forall2_refl. apply tmeval_refl.
  - eapply TMST_ProjTuple.
    + apply Forall2_refl. apply tmeval_refl.
    + assumption.
  - constructor. assumption.
  - constructor. assumption.
  - eapply TMST_CaseInj.
    + apply tmeval_refl.
    + apply Forall2_refl. apply tmeval_refl.
    + assumption.
  - constructor.
    + assumption.
    + apply Forall2_refl. apply tmeval_refl.
Qed.

Theorem preservation :
  forall Gamma t T,
  <[ Gamma |-- t \in T ]> ->
  wf_ctx Gamma ->
  forall t',
  t --> t' ->
  <[ Gamma |-- t' \in T ]>.
Proof.
  intros Gamma t T H HW. induction H using has_type_ind2; intros t' Hstep.
  - inversion Hstep.
  - inversion Hstep.
  - inversion Hstep; subst.
    + pose proof (regularity _ _ _ H HW) as Hall.
      eapply invert_typing_abs in H as [HeqT0T [HT0k Ht] ].
      * eapply pop_subst_has_type.
        { eassumption. }
        { eapply T_Conv.
          - eassumption.
          - apply tyeq_sym. eassumption.
          - assumption. }
      * apply rst1n_refl.
      * assumption.
    + eapply T_App.
      * apply IHhas_type1; assumption.
      * assumption.
      * reflexivity.
    + eapply T_Conv.
      * eapply T_App.
        { eassumption. }
        { apply IHhas_type2; assumption. }
        { reflexivity. }
      * apply tyeq_sym. eapply rst1n_trans.
        { left. apply tytmbetared_tyeval_lemma.
          - apply tyeval_refl.
          - apply step_implies_tmeval. eassumption. }
        { apply rst1n_refl. }
      * eapply pop_subst_kinding.
        { pose proof (regularity _ _ _ H HW) as HallK.
          apply kinding_pi_form in HallK as [HKT HKS]. eassumption. }
        { assumption. }
  - eapply T_Conv.
    + apply IHhas_type; assumption.
    + assumption.
    + assumption.
  - inversion Hstep; subst.
    apply T_Tuple.
    eapply Forall2_replace.
    + eassumption.
    + intros x y [Hx _]. assumption.
    + intros y [_ IH]. apply IH; assumption.
  - inversion Hstep; subst.
    + pose proof (regularity _ _ _ H HW) as Hall.
      pose proof (invert_typing_tuple _ _ _ H Ts (rst1n_refl _ _ _) Hall) as HF.
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ HF H5) as [Ti' [HTi' Ht] ].
      rewrite H0 in HTi'. inversion HTi'. subst. assumption.
    + eapply T_Proj.
      * apply IHhas_type; assumption.
      * assumption.
  - inversion Hstep; subst.
    eapply T_Inj.
    + apply IHhas_type; assumption.
    + assumption.
    + assumption.
  - inversion Hstep; subst.
    + pose proof (regularity _ _ _ H HW) as Hall.
      destruct (invert_typing_inj _ _ _ _ H Ts (rst1n_refl _ _ _) Hall) as [Ti [HTi Hv] ].
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ H0 H6) as [Ti' [HTi' [Ht _] ] ].
      rewrite HTi in HTi'. inversion HTi'. subst Ti'.
      eapply T_App.
      * eassumption.
      * assumption.
      * unfold ty_tm_betared. asolve.
    + eapply T_Case.
      * apply IHhas_type; assumption.
      * eapply Forall2_impl; try eassumption.
        intros x y [Hx _]. assumption.
      * assumption.
  - inversion Hstep.
Qed.

(* Progress *)
Lemma tyeval_type_form :
  forall T U f,
  T ==>ty U ->
  ty_form_of_type T = Some f ->
  ty_form_of_type U = Some f.
Proof.
  intros T U f H. destruct H; simpl; intros; try discriminate; assumption.
Qed.

Lemma multi_tyeval_type_form :
  forall T U f,
  T ==>*ty U ->
  ty_form_of_type T = Some f ->
  ty_form_of_type U = Some f.
Proof.
  intros T U f H. induction H; intros.
  - assumption.
  - apply IHclos_refl_trans_1n. eapply tyeval_type_form; eassumption.
Qed.

Lemma tyeq_type_form :
  forall T U f1 f2,
  T ===ty U ->
  ty_form_of_type T = Some f1 ->
  ty_form_of_type U = Some f2 ->
  f1 = f2.
Proof.
  intros T U f1 f2 H HT HU.
  apply tyeq_implies_confluence in H as [V [H1 H2] ].
  eapply multi_tyeval_type_form in H1; try eassumption.
  eapply multi_tyeval_type_form in H2; try eassumption.
  rewrite H1 in H2. inversion H2. reflexivity.
Qed.

Lemma typing_tyeq_canonical_forms_agree :
  forall Gamma t T f1,
  <[ Gamma |-- t \in T ]> ->
  ty_form_of_term t = Some f1 ->
  forall U f2,
  T ===ty U ->
  ty_form_of_type U = Some f2 ->
  f1 = f2.
Proof.
  intros Gamma t T f1 H.
  induction H; simpl; intros Ht U f2 HU Hf2; try discriminate;
  try (inversion Ht; eapply tyeq_type_form; try eassumption; reflexivity).
  eapply IHhas_type.
  - assumption.
  - eapply tyeq_trans. split; eassumption.
  - eassumption.
Qed.

Lemma typing_canonical_forms_agree :
  forall Gamma t T f1 f2,
  <[ Gamma |-- t \in T ]> ->
  ty_form_of_term t = Some f1 ->
  ty_form_of_type T = Some f2 ->
  f1 = f2.
Proof.
  intros Gamma t T f1 f2 H Ht HT.
  eapply typing_tyeq_canonical_forms_agree.
  - eassumption.
  - assumption.
  - apply rst1n_refl.
  - assumption.
Qed.

Lemma typing_tuple_length :
  forall Gamma ts T,
  <[ Gamma |-- tuple ts \in T ]> ->
  forall Ts,
  T ===ty <{{Prod Ts}}> ->
  length ts = length Ts.
Proof.
  intros Gamma ts T H.
  remember <{tuple ts}> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros Heqt Ts' Heq.
  - apply IHhas_type.
    + assumption.
    + eapply tyeq_trans; split; eassumption.
  - inversion Heqt; subst.
    apply invert_tyeq_prod in Heq.
    apply Forall2_length in H. apply Forall2_length in Heq.
    rewrite H. assumption.
Qed.

Lemma typing_inj_index :
  forall Gamma i v T,
  <[ Gamma |-- inj i v \in T ]> ->
  forall Ts,
  T ===ty <{{Sum Ts}}> ->
  exists Ti, nth_error Ts i = Some Ti.
Proof.
  intros Gamma i v T H.
  remember <{inj i v}> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros Heqt Ts' Heq.
  - apply IHhas_type.
    + assumption.
    + eapply tyeq_trans; split; eassumption.
  - inversion Heqt; subst.
    apply invert_tyeq_sum in Heq.
    destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Heq H0) as [Ti' [HTi' _] ].
    exists Ti'. assumption.
Qed.

Lemma list_progress :
  forall ts,
  Forall (fun t => value t \/ exists t', t --> t') ts ->
  Forall value ts \/
  exists vs t t' ts', ts = vs ++ t :: ts' /\ Forall value vs /\ t --> t'.
Proof.
  intros ts H.
  induction H.
  - left. constructor.
  - destruct H as [Hv | [x' Hs] ].
    + destruct IHForall as [Hvs | [vs [t [t' [ts' [Heq [Hvs Hs] ] ] ] ] ] ].
      * left. constructor; assumption.
      * right. subst l. exists (x :: vs), t, t', ts'.
        repeat split; auto.
    + right. exists nil, x, x', l.
      repeat split; auto.
Qed.

Theorem progress :
  forall Gamma t T,
  (forall x, tm_lookup Gamma x = None) ->
  <[ Gamma |-- t \in T ]> ->
  value t \/ exists t', t --> t'.
Proof.
  intros Gamma t T HG H.
  generalize dependent HG.
  induction H using has_type_ind2; intros.
  - rewrite HG in H. discriminate H.
  - left. apply v_abs.
  - right. destruct (IHhas_type1 HG) as [Hv1 | [t1' Hs1] ].
    + destruct (IHhas_type2 HG) as [Hv2 | [t2' Hs2] ].
      * destruct Hv1;
        try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
        eexists. apply ST_AppAbs. assumption.
      * eexists. apply ST_App2; eassumption.
    + eexists. apply ST_App1. eassumption.
  - apply IHhas_type. assumption.
  - destruct (list_progress ts) as [Hvs | [vs [t [t' [ts' [Heq [Hvs Hs] ] ] ] ] ] ].
    + eapply Forall2_Forall_l; try eassumption.
      intros x y [_ IH]. apply IH. assumption.
    + left. apply v_tuple. assumption.
    + right. subst ts. eexists. apply ST_Tuple; eassumption.
  - right. destruct (IHhas_type HG) as [Hv1 | [t1' Hs1] ].
    + destruct Hv1;
      try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
      pose proof (typing_tuple_length _ _ _ H Ts (rst1n_refl _ _ _)) as Hlen.
      destruct (nth_error ts i) as [v|] eqn:Hv.
      * eexists. eapply ST_ProjTuple; eassumption.
      * apply nth_error_None in Hv. rewrite Hlen in Hv.
        apply nth_error_None in Hv. rewrite H0 in Hv. discriminate Hv.
    + eexists. apply ST_Proj. eassumption.
  - destruct (IHhas_type HG) as [Hv1 | [t1' Hs1] ].
    + left. apply v_inj. assumption.
    + right. eexists. apply ST_Inj. eassumption.
  - right. destruct (IHhas_type HG) as [Hv1 | [t1' Hs1] ].
    + destruct Hv1;
      try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
      destruct (typing_inj_index _ _ _ _ H Ts (rst1n_refl _ _ _)) as [Ti HTi].
      destruct (Forall2_nth_error_r _ _ _ _ _ _ _ H0 HTi) as [t [Ht _] ].
      eexists. eapply ST_CaseInj; eassumption.
    + eexists. apply ST_Case. eassumption.
  - left. apply v_unit.
Qed.
