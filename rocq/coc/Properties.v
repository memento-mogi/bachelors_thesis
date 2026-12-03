From Stdlib Require Import List FunctionalExtensionality Relations.
From CoC Require Export Definitions.

(* Properties *)

(* Basic lemmas on term/type/kind evaluation and equivalence *)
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

Definition tmeval_append := rt1n_append Tm tm_eval_step.
Definition tyeval_append := rt1n_append Ty ty_eval_step.
Definition kieval_append := rt1n_append Ki ki_eval_step.

Scheme Ki_mut := Induction for Ki Sort Prop
with Ty_mut := Induction for Ty Sort Prop
with Tm_mut := Induction for Tm Sort Prop.

Combined Scheme Ki_Ty_Tm_mutind from Ki_mut, Ty_mut, Tm_mut.

Lemma eval_refl :
  (forall K, K ==>ki K) /\ (forall T, T ==>ty T) /\ (forall t, t ==>tm t).
Proof.
  apply Ki_Ty_Tm_mutind; intros; constructor; assumption.
Qed.

Definition kieval_refl := proj1 eval_refl.
Definition tyeval_refl := proj1 (proj2 eval_refl).
Definition tmeval_refl := proj2 (proj2 eval_refl).

Lemma tyeq_sym :
  forall S T, S ===ty T -> T ===ty S.
Proof. intros. apply clos_rst1n_sym. assumption. Qed.

Lemma tyeq_trans :
  forall S T U, (S ===ty U) /\ (U ===ty T) -> S ===ty T.
Proof.
  intros. destruct H as [H1 H2].
  eapply clos_rst1n_trans; eassumption.
Qed.

Lemma kieq_sym :
  forall K J, K ===ki J -> J ===ki K.
Proof. intros. apply clos_rst1n_sym. assumption. Qed.

Lemma kieq_trans :
  forall K J L, (K ===ki L) /\ (L ===ki J) -> K ===ki J.
Proof.
  intros. destruct H as [H1 H2].
  eapply clos_rst1n_trans; eassumption.
Qed.

(* Renaming *)

Lemma ren_eval :
  (forall t1 t2,
   t1 ==>tm t2 ->
   forall xi_Ty xi_Tm,
   (ren_Tm xi_Ty xi_Tm t1) ==>tm (ren_Tm xi_Ty xi_Tm t2))
  /\
  (forall T1 T2,
   T1 ==>ty T2 ->
   forall xi_Ty xi_Tm,
   (ren_Ty xi_Ty xi_Tm T1) ==>ty (ren_Ty xi_Ty xi_Tm T2))
  /\
  (forall K1 K2,
   K1 ==>ki K2 ->
   forall xi_Ty xi_Tm,
   (ren_Ki xi_Ty xi_Tm K1) ==>ki (ren_Ki xi_Ty xi_Tm K2)).
Proof.
  apply tm_ty_ki_eval_step_mutind; intros; asolve; try (constructor; auto; fail).
  - subst t'. eapply TMST_Red.
    + apply H.
    + apply H0.
    + unfold tm_tm_betared. asolve.
      apply ext_Tm; intros [|n]; asolve.
  - subst t'. eapply TMST_TRed.
    + apply H.
    + apply H0.
    + unfold tm_ty_betared. asolve.
      apply ext_Tm; intros [|n]; asolve.
  - subst S. eapply TST_Red.
    + apply H.
    + apply H0.
    + unfold ty_tm_betared. asolve.
      apply ext_Ty; intros [|n]; asolve.
  - subst S. eapply TST_TRed.
    + apply H.
    + apply H0.
    + unfold ty_ty_betared. asolve.
      apply ext_Ty; intros [|n]; asolve.
Qed.

Definition ren_tmeval := proj1 ren_eval.
Definition ren_tyeval := proj1 (proj2 ren_eval).
Definition ren_kieval := proj2 (proj2 ren_eval).

Lemma ren_tyeq : forall T1 T2,
  T1 ===ty T2 ->
  forall xi_Ty xi_Tm,
  (ren_Ty xi_Ty xi_Tm T1) ===ty (ren_Ty xi_Ty xi_Tm T2).
Proof.
  intros T1 T2 H. induction H as [T | T1 T2 T3 H H0 IH]; intros.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply ren_tyeval; eassumption.
    + apply IH.
Qed.

Lemma ren_kieq : forall K J,
  K ===ki J ->
  forall xi_Ty xi_Tm,
  (ren_Ki xi_Ty xi_Tm K) ===ki (ren_Ki xi_Ty xi_Tm J).
Proof.
  intros K J H. induction H as [K | K1 K2 K3 H H0 IH]; intros.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply ren_kieval; eassumption.
    + apply IH.
Qed.

(* lookups in a context extended with a term or a type declaration *)
Lemma tm_lookup_tmshift : forall G x,
  tm_lookup (map tmshift_decl G) x = option_map (ren_Ty id Datatypes.S) (tm_lookup G x).
Proof.
  intros G. induction G as [|[K|T] G' IH]; intros [|x]; asolve.
Qed.

Lemma ty_lookup_tmshift : forall G X,
  ty_lookup (map tmshift_decl G) X = option_map (ren_Ki id Datatypes.S) (ty_lookup G X).
Proof.
  intros G. induction G as [|[K|T] G' IH]; intros [|x]; asolve.
Qed.

Lemma tm_lookup_tyshift : forall G x,
  tm_lookup (map tyshift_decl G) x = option_map (ren_Ty Datatypes.S id) (tm_lookup G x).
Proof.
  intros G. induction G as [|[K|T] G' IH]; intros [|x]; asolve.
Qed.

Lemma ty_lookup_tyshift : forall G X,
  ty_lookup (map tyshift_decl G) X = option_map (ren_Ki Datatypes.S id) (ty_lookup G X).
Proof.
  intros G. induction G as [|[K|T] G' IH]; intros [|x]; asolve.
Qed.

Lemma tm_lookup_push_S : forall T G x,
  tm_lookup (G ,: T) (Datatypes.S x) = option_map (ren_Ty id Datatypes.S) (tm_lookup G x).
Proof.
  intros. apply tm_lookup_tmshift.
Qed.

Lemma ty_lookup_push : forall T G X,
  ty_lookup (G ,: T) X = option_map (ren_Ki id Datatypes.S) (ty_lookup G X).
Proof.
  intros. apply ty_lookup_tmshift.
Qed.

Lemma tm_lookup_push_ty : forall K G x,
  tm_lookup (G ,:: K) x = option_map (ren_Ty Datatypes.S id) (tm_lookup G x).
Proof.
  intros. apply tm_lookup_tyshift.
Qed.

Lemma ty_lookup_push_ty_S : forall K G X,
  ty_lookup (G ,:: K) (Datatypes.S X) = option_map (ren_Ki Datatypes.S id) (ty_lookup G X).
Proof.
  intros. apply ty_lookup_tyshift.
Qed.

(* the lookup conditions of ren_typing under a term binder and under a type binder *)
Lemma tm_lookup_up_push : forall Gamma Gamma' xi_Ty xi_Tm T,
  (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi_Tm x) = Some (ren_Ty xi_Ty xi_Tm S)) ->
  forall x S,
    tm_lookup (Gamma ,: T) x = Some S ->
    tm_lookup (Gamma' ,: {ren_Ty xi_Ty xi_Tm T}) (upRen_Tm_Tm xi_Tm x)
    = Some (ren_Ty (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm) S).
Proof.
  intros Gamma Gamma' xi_Ty xi_Tm T Hxi x S Hx.
  destruct x as [|x'].
  - inversion Hx; subst. asolve.
  - rewrite tm_lookup_push_S in Hx.
    destruct (tm_lookup Gamma x') as [S1|] eqn:EqG; try discriminate.
    inversion Hx; subst. asolve.
    rewrite tm_lookup_tmshift. rewrite (Hxi x' S1 EqG). asolve.
Qed.

Lemma ty_lookup_up_push : forall Gamma Gamma' xi_Ty xi_Tm T,
  (forall X K, ty_lookup Gamma X = Some K -> ty_lookup Gamma' (xi_Ty X) = Some (ren_Ki xi_Ty xi_Tm K)) ->
  forall X K,
    ty_lookup (Gamma ,: T) X = Some K ->
    ty_lookup (Gamma' ,: {ren_Ty xi_Ty xi_Tm T}) (upRen_Tm_Ty xi_Ty X)
    = Some (ren_Ki (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm) K).
Proof.
  intros Gamma Gamma' xi_Ty xi_Tm T Hxi X K HX.
  rewrite ty_lookup_push in HX.
  destruct (ty_lookup Gamma X) as [K1|] eqn:EqG; try discriminate.
  inversion HX; subst.
  rewrite ty_lookup_push. change (upRen_Tm_Ty xi_Ty X) with (xi_Ty X).
  rewrite (Hxi X K1 EqG). asolve.
Qed.

Lemma tm_lookup_up_push_ty : forall Gamma Gamma' xi_Ty xi_Tm K,
  (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi_Tm x) = Some (ren_Ty xi_Ty xi_Tm S)) ->
  forall x S,
    tm_lookup (Gamma ,:: K) x = Some S ->
    tm_lookup (Gamma' ,:: {ren_Ki xi_Ty xi_Tm K}) (upRen_Ty_Tm xi_Tm x)
    = Some (ren_Ty (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm) S).
Proof.
  intros Gamma Gamma' xi_Ty xi_Tm K Hxi x S Hx.
  rewrite tm_lookup_push_ty in Hx.
  destruct (tm_lookup Gamma x) as [S1|] eqn:EqG; try discriminate.
  inversion Hx; subst.
  rewrite tm_lookup_push_ty. change (upRen_Ty_Tm xi_Tm x) with (xi_Tm x).
  rewrite (Hxi x S1 EqG). asolve.
Qed.

Lemma ty_lookup_up_push_ty : forall Gamma Gamma' xi_Ty xi_Tm K,
  (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' (xi_Ty X) = Some (ren_Ki xi_Ty xi_Tm J)) ->
  forall X J,
    ty_lookup (Gamma ,:: K) X = Some J ->
    ty_lookup (Gamma' ,:: {ren_Ki xi_Ty xi_Tm K}) (upRen_Ty_Ty xi_Ty X)
    = Some (ren_Ki (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm) J).
Proof.
  intros Gamma Gamma' xi_Ty xi_Tm K Hxi X J HX.
  destruct X as [|X'].
  - inversion HX; subst. asolve.
  - rewrite ty_lookup_push_ty_S in HX.
    destruct (ty_lookup Gamma X') as [J1|] eqn:EqG; try discriminate.
    inversion HX; subst. asolve.
    rewrite ty_lookup_tyshift. rewrite (Hxi X' J1 EqG). asolve.
Qed.

Lemma ren_typing :
  (forall Gamma T K,
   <[[ Gamma |-- T \in K ]]> ->
   forall Gamma' xi_Ty xi_Tm,
   (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi_Tm x) = Some (ren_Ty xi_Ty xi_Tm S)) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' (xi_Ty X) = Some (ren_Ki xi_Ty xi_Tm J)) ->
   <[[ Gamma' |-- {ren_Ty xi_Ty xi_Tm T} \in {ren_Ki xi_Ty xi_Tm K} ]]>)
  /\
  (forall Gamma t T,
   <[ Gamma |-- t \in T ]> ->
   forall Gamma' xi_Ty xi_Tm,
   (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi_Tm x) = Some (ren_Ty xi_Ty xi_Tm S)) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' (xi_Ty X) = Some (ren_Ki xi_Ty xi_Tm J)) ->
   <[ Gamma' |-- {ren_Tm xi_Ty xi_Tm t} \in {ren_Ty xi_Ty xi_Tm T} ]>)
  /\
  (forall Gamma K,
   wf_kind Gamma K ->
   forall Gamma' xi_Ty xi_Tm,
   (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi_Tm x) = Some (ren_Ty xi_Ty xi_Tm S)) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' (xi_Ty X) = Some (ren_Ki xi_Ty xi_Tm J)) ->
   wf_kind Gamma' (ren_Ki xi_Ty xi_Tm K)).
Proof.
  apply has_kind_has_type_wf_kind_mutind; intros; simpl.
  - apply K_Var. apply H0. assumption.
  - subst GammaS. eapply K_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push. assumption.
      * apply ty_lookup_up_push. assumption.
  - subst GammaS. eapply K_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push. assumption.
      * apply ty_lookup_up_push. assumption.
  - subst K'. eapply K_App.
    + apply H; assumption.
    + apply H0; assumption.
    + change (ren_Ki xi_Ty xi_Tm (ki_tm_betared K t)
        = ki_tm_betared (ren_Ki (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm) K) (ren_Tm xi_Ty xi_Tm t)).
      unfold ki_tm_betared. asolve.
  - subst GammaS. eapply K_All.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push_ty. assumption.
      * apply ty_lookup_up_push_ty. assumption.
  - subst GammaS. eapply K_TAbs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push_ty. assumption.
      * apply ty_lookup_up_push_ty. assumption.
  - subst K''. eapply K_TApp.
    + apply H; assumption.
    + apply H0; assumption.
    + change (ren_Ki xi_Ty xi_Tm (ki_ty_betared K' T)
        = ki_ty_betared (ren_Ki (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm) K') (ren_Ty xi_Ty xi_Tm T)).
      unfold ki_ty_betared. asolve.
  - eapply K_Conv.
    + apply H; assumption.
    + apply ren_kieq. assumption.
    + apply H0; assumption.
  - apply K_Unit.
  - apply T_Var. apply H. assumption.
  - subst GammaS. eapply T_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push. assumption.
      * apply ty_lookup_up_push. assumption.
  - subst S'. eapply T_App.
    + apply H; assumption.
    + apply H0; assumption.
    + change (ren_Ty xi_Ty xi_Tm (ty_tm_betared S t2)
        = ty_tm_betared (ren_Ty (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm) S) (ren_Tm xi_Ty xi_Tm t2)).
      unfold ty_tm_betared. asolve.
  - subst GammaS. eapply T_TAbs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push_ty. assumption.
      * apply ty_lookup_up_push_ty. assumption.
  - subst T'. eapply T_TApp.
    + apply H; assumption.
    + apply H0; assumption.
    + change (ren_Ty xi_Ty xi_Tm (ty_ty_betared T S)
        = ty_ty_betared (ren_Ty (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm) T) (ren_Ty xi_Ty xi_Tm S)).
      unfold ty_ty_betared. asolve.
  - eapply T_Conv.
    + apply H; assumption.
    + apply ren_tyeq. assumption.
    + apply H0; assumption.
  - apply T_Unit.
  - apply WfK_Star.
  - subst GammaS. eapply WfK_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push. assumption.
      * apply ty_lookup_up_push. assumption.
  - subst GammaS. eapply WfK_TPi.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push_ty. assumption.
      * apply ty_lookup_up_push_ty. assumption.
Qed.

Definition ren_kinding := proj1 ren_typing.
Definition ren_has_type := proj1 (proj2 ren_typing).
Definition ren_wf_kind := proj2 (proj2 ren_typing).

(* weakening by one declaration *)
Lemma weaken_tm_decl_kinding : forall G T K S,
  <[[ G |-- T \in K ]]> ->
  <[[ G ,: S |-- {ren_Ty id Datatypes.S T} \in {ren_Ki id Datatypes.S K} ]]>.
Proof.
  intros G T K S H.
  eapply ren_kinding.
  - eassumption.
  - intros y T' Hy. rewrite tm_lookup_push_S. rewrite Hy. reflexivity.
  - intros X J HX. rewrite ty_lookup_push. change (id X) with X. rewrite HX. reflexivity.
Qed.

Lemma weaken_tm_decl_has_type : forall G t T S,
  <[ G |-- t \in T ]> ->
  <[ G ,: S |-- {ren_Tm id Datatypes.S t} \in {ren_Ty id Datatypes.S T} ]>.
Proof.
  intros G t T S H.
  eapply ren_has_type.
  - eassumption.
  - intros y T' Hy. rewrite tm_lookup_push_S. rewrite Hy. reflexivity.
  - intros X J HX. rewrite ty_lookup_push. change (id X) with X. rewrite HX. reflexivity.
Qed.

Lemma weaken_tm_decl_wf_kind : forall G K S,
  wf_kind G K ->
  wf_kind (G ,: S) (ren_Ki id Datatypes.S K).
Proof.
  intros G K S H.
  eapply ren_wf_kind.
  - eassumption.
  - intros y T' Hy. rewrite tm_lookup_push_S. rewrite Hy. reflexivity.
  - intros X J HX. rewrite ty_lookup_push. change (id X) with X. rewrite HX. reflexivity.
Qed.

Lemma weaken_ty_decl_kinding : forall G T K J,
  <[[ G |-- T \in K ]]> ->
  <[[ G ,:: J |-- {ren_Ty Datatypes.S id T} \in {ren_Ki Datatypes.S id K} ]]>.
Proof.
  intros G T K J H.
  eapply ren_kinding.
  - eassumption.
  - intros y T' Hy. rewrite tm_lookup_push_ty. change (id y) with y. rewrite Hy. reflexivity.
  - intros X J' HX. rewrite ty_lookup_push_ty_S. rewrite HX. reflexivity.
Qed.

Lemma weaken_ty_decl_has_type : forall G t T J,
  <[ G |-- t \in T ]> ->
  <[ G ,:: J |-- {ren_Tm Datatypes.S id t} \in {ren_Ty Datatypes.S id T} ]>.
Proof.
  intros G t T J H.
  eapply ren_has_type.
  - eassumption.
  - intros y T' Hy. rewrite tm_lookup_push_ty. change (id y) with y. rewrite Hy. reflexivity.
  - intros X J' HX. rewrite ty_lookup_push_ty_S. rewrite HX. reflexivity.
Qed.

Lemma weaken_ty_decl_wf_kind : forall G K J,
  wf_kind G K ->
  wf_kind (G ,:: J) (ren_Ki Datatypes.S id K).
Proof.
  intros G K J H.
  eapply ren_wf_kind.
  - eassumption.
  - intros y T' Hy. rewrite tm_lookup_push_ty. change (id y) with y. rewrite Hy. reflexivity.
  - intros X J' HX. rewrite ty_lookup_push_ty_S. rewrite HX. reflexivity.
Qed.

(* Substitution *)

Lemma subst_tm_tm_betared : forall t v sigma_Ty sigma_Tm,
  subst_Tm sigma_Ty sigma_Tm (tm_tm_betared t v) =
  tm_tm_betared (subst_Tm (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) t) (subst_Tm sigma_Ty sigma_Tm v).
Proof.
  intros. unfold tm_tm_betared. asolve.
  apply ext_Tm; intros [|n]; asolve.
Qed.

Lemma subst_tm_ty_betared : forall t T sigma_Ty sigma_Tm,
  subst_Tm sigma_Ty sigma_Tm (tm_ty_betared t T) =
  tm_ty_betared (subst_Tm (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) t) (subst_Ty sigma_Ty sigma_Tm T).
Proof.
  intros. unfold tm_ty_betared. asolve.
  apply ext_Tm; intros [|n]; asolve.
Qed.

Lemma subst_ty_tm_betared : forall T v sigma_Ty sigma_Tm,
  subst_Ty sigma_Ty sigma_Tm (ty_tm_betared T v) =
  ty_tm_betared (subst_Ty (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) T) (subst_Tm sigma_Ty sigma_Tm v).
Proof.
  intros. unfold ty_tm_betared. asolve.
  apply ext_Ty; intros [|n]; asolve.
Qed.

Lemma subst_ty_ty_betared : forall T S sigma_Ty sigma_Tm,
  subst_Ty sigma_Ty sigma_Tm (ty_ty_betared T S) =
  ty_ty_betared (subst_Ty (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) T) (subst_Ty sigma_Ty sigma_Tm S).
Proof.
  intros. unfold ty_ty_betared. asolve.
  apply ext_Ty; intros [|n]; asolve.
Qed.

Lemma subst_ki_tm_betared : forall K v sigma_Ty sigma_Tm,
  subst_Ki sigma_Ty sigma_Tm (ki_tm_betared K v) =
  ki_tm_betared (subst_Ki (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) K) (subst_Tm sigma_Ty sigma_Tm v).
Proof.
  intros. unfold ki_tm_betared. asolve.
  apply ext_Ki; intros [|n]; asolve.
Qed.

Lemma subst_ki_ty_betared : forall K S sigma_Ty sigma_Tm,
  subst_Ki sigma_Ty sigma_Tm (ki_ty_betared K S) =
  ki_ty_betared (subst_Ki (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) K) (subst_Ty sigma_Ty sigma_Tm S).
Proof.
  intros. unfold ki_ty_betared. asolve.
  apply ext_Ki; intros [|n]; asolve.
Qed.

Lemma subst_eval :
  (forall t1 t2,
   t1 ==>tm t2 ->
   forall sigma_Ty sigma_Tm,
   (subst_Tm sigma_Ty sigma_Tm t1) ==>tm (subst_Tm sigma_Ty sigma_Tm t2))
  /\
  (forall T1 T2,
   T1 ==>ty T2 ->
   forall sigma_Ty sigma_Tm,
   (subst_Ty sigma_Ty sigma_Tm T1) ==>ty (subst_Ty sigma_Ty sigma_Tm T2))
  /\
  (forall K1 K2,
   K1 ==>ki K2 ->
   forall sigma_Ty sigma_Tm,
   (subst_Ki sigma_Ty sigma_Tm K1) ==>ki (subst_Ki sigma_Ty sigma_Tm K2)).
Proof.
  apply tm_ty_ki_eval_step_mutind; intros; asolve; try (constructor; auto; fail);
  try apply tmeval_refl; try apply tyeval_refl.
  - subst t'. eapply TMST_Red.
    + apply H.
    + apply H0.
    + apply subst_tm_tm_betared.
  - subst t'. eapply TMST_TRed.
    + apply H.
    + apply H0.
    + apply subst_tm_ty_betared.
  - subst S. eapply TST_Red.
    + apply H.
    + apply H0.
    + apply subst_ty_tm_betared.
  - subst S. eapply TST_TRed.
    + apply H.
    + apply H0.
    + apply subst_ty_ty_betared.
Qed.

Definition subst_tmeval := proj1 subst_eval.
Definition subst_tyeval := proj1 (proj2 subst_eval).
Definition subst_kieval := proj2 (proj2 subst_eval).

Lemma subst_tyeq : forall T1 T2,
  T1 ===ty T2 ->
  forall sigma_Ty sigma_Tm,
  (subst_Ty sigma_Ty sigma_Tm T1) ===ty (subst_Ty sigma_Ty sigma_Tm T2).
Proof.
  intros T1 T2 H. induction H as [T | T1 T2 T3 H H0 IH]; intros.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply subst_tyeval; eassumption.
    + apply IH.
Qed.

Lemma subst_kieq : forall K J,
  K ===ki J ->
  forall sigma_Ty sigma_Tm,
  (subst_Ki sigma_Ty sigma_Tm K) ===ki (subst_Ki sigma_Ty sigma_Tm J).
Proof.
  intros K J H. induction H as [K | K1 K2 K3 H H0 IH]; intros.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply subst_kieval; eassumption.
    + apply IH.
Qed.

(* the lookup conditions of subst_typing under a term binder and under a type binder *)
Lemma tm_lookup_subst_push : forall Gamma Gamma' sigma_Ty sigma_Tm T,
  (forall x S, tm_lookup Gamma x = Some S ->
   <[ Gamma' |-- {sigma_Tm x} \in {subst_Ty sigma_Ty sigma_Tm S} ]>) ->
  forall x S,
    tm_lookup (Gamma ,: T) x = Some S ->
    <[ Gamma' ,: {subst_Ty sigma_Ty sigma_Tm T} |-- {up_Tm_Tm sigma_Tm x}
       \in {subst_Ty (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) S} ]>.
Proof.
  intros Gamma Gamma' sigma_Ty sigma_Tm T Hsig x S Hx.
  destruct x as [|x'].
  - inversion Hx; subst. asolve. apply T_Var. asolve.
  - rewrite tm_lookup_push_S in Hx.
    destruct (tm_lookup Gamma x') as [S1|] eqn:EqG; try discriminate.
    inversion Hx; subst.
    replace (subst_Ty (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) (ren_Ty id Datatypes.S S1))
      with (ren_Ty id Datatypes.S (subst_Ty sigma_Ty sigma_Tm S1)) by asolve.
    apply weaken_tm_decl_has_type. apply Hsig. assumption.
Qed.

Lemma ty_lookup_subst_push : forall Gamma Gamma' sigma_Ty sigma_Tm T,
  (forall X K, ty_lookup Gamma X = Some K ->
   <[[ Gamma' |-- {sigma_Ty X} \in {subst_Ki sigma_Ty sigma_Tm K} ]]>) ->
  forall X K,
    ty_lookup (Gamma ,: T) X = Some K ->
    <[[ Gamma' ,: {subst_Ty sigma_Ty sigma_Tm T} |-- {up_Tm_Ty sigma_Ty X}
        \in {subst_Ki (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) K} ]]>.
Proof.
  intros Gamma Gamma' sigma_Ty sigma_Tm T Hsig X K HX.
  rewrite ty_lookup_push in HX.
  destruct (ty_lookup Gamma X) as [K1|] eqn:EqG; try discriminate.
  inversion HX; subst.
  replace (subst_Ki (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) (ren_Ki id Datatypes.S K1))
    with (ren_Ki id Datatypes.S (subst_Ki sigma_Ty sigma_Tm K1)) by asolve.
  apply weaken_tm_decl_kinding. apply Hsig. assumption.
Qed.

Lemma tm_lookup_subst_push_ty : forall Gamma Gamma' sigma_Ty sigma_Tm K,
  (forall x S, tm_lookup Gamma x = Some S ->
   <[ Gamma' |-- {sigma_Tm x} \in {subst_Ty sigma_Ty sigma_Tm S} ]>) ->
  forall x S,
    tm_lookup (Gamma ,:: K) x = Some S ->
    <[ Gamma' ,:: {subst_Ki sigma_Ty sigma_Tm K} |-- {up_Ty_Tm sigma_Tm x}
       \in {subst_Ty (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) S} ]>.
Proof.
  intros Gamma Gamma' sigma_Ty sigma_Tm K Hsig x S Hx.
  rewrite tm_lookup_push_ty in Hx.
  destruct (tm_lookup Gamma x) as [S1|] eqn:EqG; try discriminate.
  inversion Hx; subst.
  replace (subst_Ty (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) (ren_Ty Datatypes.S id S1))
    with (ren_Ty Datatypes.S id (subst_Ty sigma_Ty sigma_Tm S1)) by asolve.
  apply weaken_ty_decl_has_type. apply Hsig. assumption.
Qed.

Lemma ty_lookup_subst_push_ty : forall Gamma Gamma' sigma_Ty sigma_Tm K,
  (forall X J, ty_lookup Gamma X = Some J ->
   <[[ Gamma' |-- {sigma_Ty X} \in {subst_Ki sigma_Ty sigma_Tm J} ]]>) ->
  forall X J,
    ty_lookup (Gamma ,:: K) X = Some J ->
    <[[ Gamma' ,:: {subst_Ki sigma_Ty sigma_Tm K} |-- {up_Ty_Ty sigma_Ty X}
        \in {subst_Ki (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) J} ]]>.
Proof.
  intros Gamma Gamma' sigma_Ty sigma_Tm K Hsig X J HX.
  destruct X as [|X'].
  - inversion HX; subst. asolve. apply K_Var. asolve.
  - rewrite ty_lookup_push_ty_S in HX.
    destruct (ty_lookup Gamma X') as [J1|] eqn:EqG; try discriminate.
    inversion HX; subst.
    replace (subst_Ki (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) (ren_Ki Datatypes.S id J1))
      with (ren_Ki Datatypes.S id (subst_Ki sigma_Ty sigma_Tm J1)) by asolve.
    apply weaken_ty_decl_kinding. apply Hsig. assumption.
Qed.

Lemma subst_typing :
  (forall Gamma T K,
   <[[ Gamma |-- T \in K ]]> ->
   forall Gamma' sigma_Ty sigma_Tm,
   (forall x S, tm_lookup Gamma x = Some S ->
    <[ Gamma' |-- {sigma_Tm x} \in {subst_Ty sigma_Ty sigma_Tm S} ]>) ->
   (forall X J, ty_lookup Gamma X = Some J ->
    <[[ Gamma' |-- {sigma_Ty X} \in {subst_Ki sigma_Ty sigma_Tm J} ]]>) ->
   <[[ Gamma' |-- {subst_Ty sigma_Ty sigma_Tm T} \in {subst_Ki sigma_Ty sigma_Tm K} ]]>)
  /\
  (forall Gamma t T,
   <[ Gamma |-- t \in T ]> ->
   forall Gamma' sigma_Ty sigma_Tm,
   (forall x S, tm_lookup Gamma x = Some S ->
    <[ Gamma' |-- {sigma_Tm x} \in {subst_Ty sigma_Ty sigma_Tm S} ]>) ->
   (forall X J, ty_lookup Gamma X = Some J ->
    <[[ Gamma' |-- {sigma_Ty X} \in {subst_Ki sigma_Ty sigma_Tm J} ]]>) ->
   <[ Gamma' |-- {subst_Tm sigma_Ty sigma_Tm t} \in {subst_Ty sigma_Ty sigma_Tm T} ]>)
  /\
  (forall Gamma K,
   wf_kind Gamma K ->
   forall Gamma' sigma_Ty sigma_Tm,
   (forall x S, tm_lookup Gamma x = Some S ->
    <[ Gamma' |-- {sigma_Tm x} \in {subst_Ty sigma_Ty sigma_Tm S} ]>) ->
   (forall X J, ty_lookup Gamma X = Some J ->
    <[[ Gamma' |-- {sigma_Ty X} \in {subst_Ki sigma_Ty sigma_Tm J} ]]>) ->
   wf_kind Gamma' (subst_Ki sigma_Ty sigma_Tm K)).
Proof.
  apply has_kind_has_type_wf_kind_mutind; intros; simpl.
  - apply H0. assumption.
  - subst GammaS. eapply K_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push. assumption.
      * apply ty_lookup_subst_push. assumption.
  - subst GammaS. eapply K_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push. assumption.
      * apply ty_lookup_subst_push. assumption.
  - subst K'. eapply K_App.
    + apply H; assumption.
    + apply H0; assumption.
    + apply subst_ki_tm_betared.
  - subst GammaS. eapply K_All.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push_ty. assumption.
      * apply ty_lookup_subst_push_ty. assumption.
  - subst GammaS. eapply K_TAbs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push_ty. assumption.
      * apply ty_lookup_subst_push_ty. assumption.
  - subst K''. eapply K_TApp.
    + apply H; assumption.
    + apply H0; assumption.
    + apply subst_ki_ty_betared.
  - eapply K_Conv.
    + apply H; assumption.
    + apply subst_kieq. assumption.
    + apply H0; assumption.
  - apply K_Unit.
  - apply H. assumption.
  - subst GammaS. eapply T_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push. assumption.
      * apply ty_lookup_subst_push. assumption.
  - subst S'. eapply T_App.
    + apply H; assumption.
    + apply H0; assumption.
    + apply subst_ty_tm_betared.
  - subst GammaS. eapply T_TAbs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push_ty. assumption.
      * apply ty_lookup_subst_push_ty. assumption.
  - subst T'. eapply T_TApp.
    + apply H; assumption.
    + apply H0; assumption.
    + apply subst_ty_ty_betared.
  - eapply T_Conv.
    + apply H; assumption.
    + apply subst_tyeq. assumption.
    + apply H0; assumption.
  - apply T_Unit.
  - apply WfK_Star.
  - subst GammaS. eapply WfK_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push. assumption.
      * apply ty_lookup_subst_push. assumption.
  - subst GammaS. eapply WfK_TPi.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push_ty. assumption.
      * apply ty_lookup_subst_push_ty. assumption.
Qed.

Definition subst_kinding := proj1 subst_typing.
Definition subst_has_type := proj1 (proj2 subst_typing).
Definition subst_wf_kind := proj2 (proj2 subst_typing).

(* well-formed contexts *)
Lemma wf_ctx_tm_lookup : forall Gamma,
  wf_ctx Gamma ->
  forall x T, tm_lookup Gamma x = Some T -> <[[ Gamma |-- T \in * ]]>.
Proof.
  intros Gamma H. induction H; intros x U Hx.
  - discriminate Hx.
  - rewrite tm_lookup_push_ty in Hx.
    destruct (tm_lookup Gamma x) as [S1|] eqn:EqG; try discriminate.
    inversion Hx; subst.
    change <{| * |}> with (ren_Ki Datatypes.S id KiStar).
    apply weaken_ty_decl_kinding. eapply IHwf_ctx. eassumption.
  - change <{| * |}> with (ren_Ki id Datatypes.S KiStar).
    destruct x as [|x'].
    + inversion Hx; subst.
      apply weaken_tm_decl_kinding. assumption.
    + rewrite tm_lookup_push_S in Hx.
      destruct (tm_lookup Gamma x') as [S1|] eqn:EqG; try discriminate.
      inversion Hx; subst.
      apply weaken_tm_decl_kinding. eapply IHwf_ctx. eassumption.
Qed.

(* inversion for has_kind on a Pi-type, through arbitrarily many K_Conv wraps *)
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

(* inversion for has_kind on a Forall-type, through arbitrarily many K_Conv wraps *)
Lemma kinding_all_form : forall Gamma K T J,
  <[[ Gamma |-- -/::K, T \in J ]]> ->
  wf_kind Gamma K /\
  <[[ Gamma ,:: K |-- T \in * ]]>.
Proof.
  intros Gamma K T J H.
  remember <{{-/::K,T}}> as Ty0.
  generalize dependent HeqTy0.
  induction H; try discriminate; intros.
  - inversion HeqTy0; subst. split; assumption.
  - apply IHhas_kind. assumption.
Qed.

(* the lookup conditions of subst_typing for substituting v for the newest term variable *)
Lemma pop_lookup : forall Gamma T' v,
  <[ Gamma |-- v \in T' ]> ->
  (forall x S, tm_lookup (Gamma ,: T') x = Some S ->
   <[ Gamma |-- {scons v TmVar x} \in {subst_Ty TyVar (scons v TmVar) S} ]>) /\
  (forall X K, ty_lookup (Gamma ,: T') X = Some K ->
   <[[ Gamma |-- {TyVar X} \in {subst_Ki TyVar (scons v TmVar) K} ]]>).
Proof.
  intros Gamma T' v Hv. split.
  - intros [|x] S H.
    + inversion H. asolve.
    + rewrite tm_lookup_push_S in H.
      destruct (tm_lookup Gamma x) eqn:E; inversion H. asolve. apply T_Var. assumption.
  - intros X K H. rewrite ty_lookup_push in H.
    destruct (ty_lookup Gamma X) eqn:E; inversion H. asolve. apply K_Var. assumption.
Qed.

Lemma pop_subst_kinding : forall T' Gamma S v,
  <[[ Gamma ,: T' |-- S \in * ]]> ->
  <[ Gamma |-- v \in T' ]> ->
  <[[ Gamma |-- {ty_tm_betared S v} \in * ]]>.
Proof.
  intros. apply pop_lookup in H0 as [H1 H2].
  unfold ty_tm_betared. change <{|*|}> with (subst_Ki TyVar (scons v TmVar) KiStar).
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

(* the lookup conditions of subst_typing for substituting S for the newest type variable *)
Lemma pop_lookup_ty : forall Gamma K S,
  <[[ Gamma |-- S \in K ]]> ->
  (forall x T, tm_lookup (Gamma ,:: K) x = Some T ->
   <[ Gamma |-- {TmVar x} \in {subst_Ty (scons S TyVar) TmVar T} ]>) /\
  (forall X J, ty_lookup (Gamma ,:: K) X = Some J ->
   <[[ Gamma |-- {scons S TyVar X} \in {subst_Ki (scons S TyVar) TmVar J} ]]>).
Proof.
  intros Gamma K S HS. split.
  - intros x T H. rewrite tm_lookup_push_ty in H.
    destruct (tm_lookup Gamma x) eqn:E; inversion H. asolve. apply T_Var. assumption.
  - intros [|X] J H.
    + inversion H. asolve.
    + rewrite ty_lookup_push_ty_S in H.
      destruct (ty_lookup Gamma X) eqn:E; inversion H. asolve. apply K_Var. assumption.
Qed.

Lemma pop_subst_ty_kinding : forall K Gamma T S,
  <[[ Gamma ,:: K |-- T \in * ]]> ->
  <[[ Gamma |-- S \in K ]]> ->
  <[[ Gamma |-- {ty_ty_betared T S} \in * ]]>.
Proof.
  intros. apply pop_lookup_ty in H0 as [H1 H2].
  unfold ty_ty_betared. change <{|*|}> with (subst_Ki (scons S TyVar) TmVar KiStar).
  eapply subst_kinding; eassumption.
Qed.

Lemma pop_subst_ty_has_type : forall K Gamma t T S,
  <[ Gamma ,:: K |-- t \in T ]> ->
  <[[ Gamma |-- S \in K ]]> ->
  <[ Gamma |-- {tm_ty_betared t S} \in {ty_ty_betared T S} ]>.
Proof.
  intros. apply pop_lookup_ty in H0 as [H1 H2].
  unfold tm_ty_betared, ty_ty_betared.
  eapply subst_has_type; eassumption.
Qed.

(* Regularity *)
Lemma regularity :
  forall Gamma t T,
  <[ Gamma |-- t \in T ]> ->
  wf_ctx Gamma ->
  <[[ Gamma |-- T \in * ]]>.
Proof.
  intros Gamma t T H.
  induction H; intros HW.
  - eapply wf_ctx_tm_lookup; eassumption.
  - subst GammaS. eapply K_Pi.
    + assumption.
    + reflexivity.
    + apply IHhas_type. apply WfC_Tm; assumption.
  - pose proof (IHhas_type1 HW) as HK.
    apply kinding_pi_form in HK as [HKT HKS].
    subst S'. eapply pop_subst_kinding; eassumption.
  - subst GammaS. eapply K_All.
    + assumption.
    + reflexivity.
    + apply IHhas_type. apply WfC_Ty; assumption.
  - pose proof (IHhas_type HW) as HK.
    apply kinding_all_form in HK as [HKK HKT].
    subst T'. eapply pop_subst_ty_kinding; eassumption.
  - assumption.
  - apply K_Unit.
Qed.

(* confluence *)
Lemma up_Tm_Tm_tmeval : forall sigma sigma',
  (forall n, (sigma n) ==>tm (sigma' n)) ->
  forall n, (up_Tm_Tm sigma n) ==>tm (up_Tm_Tm sigma' n).
Proof.
  intros. destruct n.
  - constructor.
  - apply ren_tmeval. apply H.
Qed.

Lemma up_Ty_Tm_tmeval : forall sigma sigma',
  (forall n, (sigma n) ==>tm (sigma' n)) ->
  forall n, (up_Ty_Tm sigma n) ==>tm (up_Ty_Tm sigma' n).
Proof.
  intros. apply ren_tmeval. apply H.
Qed.

Lemma up_Tm_Ty_tyeval : forall sigma sigma',
  (forall n, (sigma n) ==>ty (sigma' n)) ->
  forall n, (up_Tm_Ty sigma n) ==>ty (up_Tm_Ty sigma' n).
Proof.
  intros. apply ren_tyeval. apply H.
Qed.

Lemma up_Ty_Ty_tyeval : forall sigma sigma',
  (forall n, (sigma n) ==>ty (sigma' n)) ->
  forall n, (up_Ty_Ty sigma n) ==>ty (up_Ty_Ty sigma' n).
Proof.
  intros. destruct n.
  - constructor.
  - apply ren_tyeval. apply H.
Qed.

Lemma subst_eval_lemma :
  (forall t t',
   t ==>tm t' ->
   forall sigma_Ty sigma_Ty' sigma_Tm sigma_Tm',
   (forall n, (sigma_Ty n) ==>ty (sigma_Ty' n)) ->
   (forall n, (sigma_Tm n) ==>tm (sigma_Tm' n)) ->
   subst_Tm sigma_Ty sigma_Tm t ==>tm subst_Tm sigma_Ty' sigma_Tm' t')
  /\
  (forall T T',
   T ==>ty T' ->
   forall sigma_Ty sigma_Ty' sigma_Tm sigma_Tm',
   (forall n, (sigma_Ty n) ==>ty (sigma_Ty' n)) ->
   (forall n, (sigma_Tm n) ==>tm (sigma_Tm' n)) ->
   subst_Ty sigma_Ty sigma_Tm T ==>ty subst_Ty sigma_Ty' sigma_Tm' T')
  /\
  (forall K K',
   K ==>ki K' ->
   forall sigma_Ty sigma_Ty' sigma_Tm sigma_Tm',
   (forall n, (sigma_Ty n) ==>ty (sigma_Ty' n)) ->
   (forall n, (sigma_Tm n) ==>tm (sigma_Tm' n)) ->
   subst_Ki sigma_Ty sigma_Tm K ==>ki subst_Ki sigma_Ty' sigma_Tm' K').
Proof.
  apply tm_ty_ki_eval_step_mutind; intros; simpl.
  - apply H0.
  - constructor.
  - constructor.
    + apply H; assumption.
    + apply H0.
      * apply up_Tm_Ty_tyeval. assumption.
      * apply up_Tm_Tm_tmeval. assumption.
  - constructor.
    + apply H; assumption.
    + apply H0; assumption.
  - eapply TMST_Red.
    + apply H.
      * apply up_Tm_Ty_tyeval. eassumption.
      * apply up_Tm_Tm_tmeval. eassumption.
    + apply H0; eassumption.
    + subst t'. apply subst_tm_tm_betared.
  - constructor.
    + apply H; assumption.
    + apply H0.
      * apply up_Ty_Ty_tyeval. assumption.
      * apply up_Ty_Tm_tmeval. assumption.
  - constructor.
    + apply H; assumption.
    + apply H0; assumption.
  - eapply TMST_TRed.
    + apply H.
      * apply up_Ty_Ty_tyeval. eassumption.
      * apply up_Ty_Tm_tmeval. eassumption.
    + apply H0; eassumption.
    + subst t'. apply subst_tm_ty_betared.
  - apply H.
  - constructor.
  - constructor.
    + apply H; assumption.
    + apply H0.
      * apply up_Tm_Ty_tyeval. assumption.
      * apply up_Tm_Tm_tmeval. assumption.
  - constructor.
    + apply H; assumption.
    + apply H0.
      * apply up_Tm_Ty_tyeval. assumption.
      * apply up_Tm_Tm_tmeval. assumption.
  - constructor.
    + apply H; assumption.
    + apply H0; assumption.
  - eapply TST_Red.
    + apply H.
      * apply up_Tm_Ty_tyeval. eassumption.
      * apply up_Tm_Tm_tmeval. eassumption.
    + apply H0; eassumption.
    + subst S. apply subst_ty_tm_betared.
  - constructor.
    + apply H; assumption.
    + apply H0.
      * apply up_Ty_Ty_tyeval. assumption.
      * apply up_Ty_Tm_tmeval. assumption.
  - constructor.
    + apply H; assumption.
    + apply H0.
      * apply up_Ty_Ty_tyeval. assumption.
      * apply up_Ty_Tm_tmeval. assumption.
  - constructor.
    + apply H; assumption.
    + apply H0; assumption.
  - eapply TST_TRed.
    + apply H.
      * apply up_Ty_Ty_tyeval. eassumption.
      * apply up_Ty_Tm_tmeval. eassumption.
    + apply H0; eassumption.
    + subst S. apply subst_ty_ty_betared.
  - constructor.
  - constructor.
    + apply H; assumption.
    + apply H0.
      * apply up_Tm_Ty_tyeval. assumption.
      * apply up_Tm_Tm_tmeval. assumption.
  - constructor.
    + apply H; assumption.
    + apply H0.
      * apply up_Ty_Ty_tyeval. assumption.
      * apply up_Ty_Tm_tmeval. assumption.
Qed.

Definition tm_subst_eval_lemma := proj1 subst_eval_lemma.
Definition ty_subst_eval_lemma := proj1 (proj2 subst_eval_lemma).
Definition ki_subst_eval_lemma := proj2 (proj2 subst_eval_lemma).

Lemma tmtmbetared_tmeval_lemma :
  forall t1 t2 t1' t2',
    (t1 ==>tm t1') ->
    (t2 ==>tm t2') ->
    tm_tm_betared t1 t2 ==>tm tm_tm_betared t1' t2'.
Proof.
  intros. unfold tm_tm_betared. apply tm_subst_eval_lemma.
  - assumption.
  - intros n. constructor.
  - intros [|n]; asolve. constructor.
Qed.

Lemma tmtybetared_tmeval_lemma :
  forall t1 T1 t2 T2,
    (t1 ==>tm t2) ->
    (T1 ==>ty T2) ->
    tm_ty_betared t1 T1 ==>tm tm_ty_betared t2 T2.
Proof.
  intros. unfold tm_ty_betared. apply tm_subst_eval_lemma.
  - assumption.
  - intros [|n]; asolve. constructor.
  - intros n. constructor.
Qed.

Lemma tytmbetared_tyeval_lemma :
  forall T1 T2 t1 t2,
    (T1 ==>ty T2) ->
    (t1 ==>tm t2) ->
    ty_tm_betared T1 t1 ==>ty ty_tm_betared T2 t2.
Proof.
  intros. unfold ty_tm_betared. apply ty_subst_eval_lemma.
  - assumption.
  - intros n. constructor.
  - intros [|n]; asolve. constructor.
Qed.

Lemma tytybetared_tyeval_lemma :
  forall T1 T2 S1 S2,
    (T1 ==>ty T2) ->
    (S1 ==>ty S2) ->
    ty_ty_betared T1 S1 ==>ty ty_ty_betared T2 S2.
Proof.
  intros. unfold ty_ty_betared. apply ty_subst_eval_lemma.
  - assumption.
  - intros [|n]; asolve. constructor.
  - intros n. constructor.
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
   exists T4, (T2 ==>ty T4) /\ (T3 ==>ty T4))
  /\
  (forall K1 K2,
   K1 ==>ki K2 ->
   forall K3, K1 ==>ki K3 ->
   exists K4, (K2 ==>ki K4) /\ (K3 ==>ki K4)).
Proof.
  apply tm_ty_ki_eval_step_mutind.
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
  - intros * * * * * Ht1 IHt1 Ht2 IHt2 Heq t3 HU.
    subst t'. inversion HU; subst.
    + inversion H1; subst.
      apply IHt1 in H5 as [V1 [IH11 IH12] ].
      apply IHt2 in H3 as [V2 [IH21 IH22] ].
      exists (tm_tm_betared V1 V2). split.
      * apply tmtmbetared_tmeval_lemma; assumption.
      * eapply TMST_Red; try reflexivity; assumption.
    + apply IHt1 in H2 as [V1 [IH11 IH12] ].
      apply IHt2 in H4 as [V2 [IH21 IH22] ].
      exists (tm_tm_betared V1 V2). split.
      * apply tmtmbetared_tmeval_lemma; assumption.
      * apply tmtmbetared_tmeval_lemma; assumption.
  - intros K1 J1 t1 t1' HK IHK Ht IHt t3 HU.
    inversion HU; subst.
    apply IHK in H1 as [VK [IHK1 IHK2] ].
    apply IHt in H3 as [Vt [IHt1 IHt2] ].
    exists <{\::VK, Vt}>. split; constructor; assumption.
  - intros t1 t1' T1 T2 Ht1 IHt1 HT IHT t3 HU.
    inversion HU; subst.
    + apply IHt1 in H1 as [V1 [IH11 IH12] ].
      apply IHT in H3 as [V2 [IH21 IH22] ].
      exists <{V1 [V2]}>. split; constructor; assumption.
    + inversion Ht1. subst.
      assert (HT1' : <{\::K, t0}> ==>tm <{\::K, t1'0}>).
      { constructor.
        - apply kieval_refl.
        - assumption. }
      apply IHt1 in HT1' as [V1 [IH11 IH12] ].
      apply IHT in H2 as [V2 [IH21 IH22] ].
      inversion IH11. subst V1. inversion IH12. subst.
      exists (tm_ty_betared t1' V2). split.
      * eapply TMST_TRed; try reflexivity; assumption.
      * apply tmtybetared_tmeval_lemma; assumption.
  - intros * * * * * Ht1 IHt1 HT IHT Heq t3 HU.
    subst t'. inversion HU; subst.
    + inversion H1; subst.
      apply IHt1 in H5 as [V1 [IH11 IH12] ].
      apply IHT in H3 as [V2 [IH21 IH22] ].
      exists (tm_ty_betared V1 V2). split.
      * apply tmtybetared_tmeval_lemma; assumption.
      * eapply TMST_TRed; try reflexivity; assumption.
    + apply IHt1 in H2 as [V1 [IH11 IH12] ].
      apply IHT in H4 as [V2 [IH21 IH22] ].
      exists (tm_ty_betared V1 V2). split.
      * apply tmtybetared_tmeval_lemma; assumption.
      * apply tmtybetared_tmeval_lemma; assumption.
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
      exists (ty_tm_betared V1 Vt). split.
      * apply tytmbetared_tyeval_lemma; assumption.
      * apply tytmbetared_tyeval_lemma; assumption.
  - intros K1 J1 T1 S1 HK IHK HT IHT T3 HU.
    inversion HU; subst.
    apply IHK in H1 as [VK [IHK1 IHK2] ].
    apply IHT in H3 as [VT [IHT1 IHT2] ].
    exists <{{-/::VK, VT}}>. split; constructor; assumption.
  - intros K1 J1 T1 S1 HK IHK HT IHT T3 HU.
    inversion HU; subst.
    apply IHK in H1 as [VK [IHK1 IHK2] ].
    apply IHT in H3 as [VT [IHT1 IHT2] ].
    exists <{{\::VK, VT}}>. split; constructor; assumption.
  - intros T1 S1 T2 S2 HT1 IHT1 HT2 IHT2 T3 HU.
    inversion HU; subst.
    + apply IHT1 in H1 as [V1 [IH11 IH12] ].
      apply IHT2 in H3 as [V2 [IH21 IH22] ].
      exists <{{V1 [V2]}}>. split; constructor; assumption.
    + assert (HT1' : <{{\::K, T0}}> ==>ty <{{\::K, S0}}>).
      { constructor.
        - apply kieval_refl.
        - assumption. }
      apply IHT1 in HT1' as [V1 [IH11 IH12] ].
      inversion HT1; subst.
      inversion IH11; subst.
      inversion IH12; subst.
      apply IHT2 in H2 as [V2 [IH21 IH22] ].
      exists (ty_ty_betared S1 V2). split.
      * eapply TST_TRed; [eassumption | eassumption | reflexivity].
      * apply tytybetared_tyeval_lemma; assumption.
  - intros K T1 S1 T2 S2 S HT1 IHT1 HT2 IHT2 Heq T3 HU.
    subst S. inversion HU; subst.
    + inversion H1; subst.
      apply IHT1 in H5 as [V1 [IH11 IH12] ].
      apply IHT2 in H3 as [V2 [IH21 IH22] ].
      exists (ty_ty_betared V1 V2). split.
      * apply tytybetared_tyeval_lemma; assumption.
      * eapply TST_TRed; [eassumption | eassumption | reflexivity].
    + apply IHT1 in H2 as [V1 [IH11 IH12] ].
      apply IHT2 in H4 as [V2 [IH21 IH22] ].
      exists (ty_ty_betared V1 V2). split.
      * apply tytybetared_tyeval_lemma; assumption.
      * apply tytybetared_tyeval_lemma; assumption.
  - intros. inversion H.
    exists <{| * |}>. split; constructor.
  - intros T1 K1 T2 K2 HT IHT HK IHK K3 HU.
    inversion HU; subst.
    apply IHT in H1 as [VT [IHT1 IHT2] ].
    apply IHK in H3 as [VK [IHK1 IHK2] ].
    exists <{| Pi VT, VK |}>. split; constructor; assumption.
  - intros K1 J1 K2 J2 HK1 IHK1 HK2 IHK2 K3 HU.
    inversion HU; subst.
    apply IHK1 in H1 as [V1 [IH11 IH12] ].
    apply IHK2 in H3 as [V2 [IH21 IH22] ].
    exists <{| Pi :: V1, V2 |}>. split; constructor; assumption.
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
  - destruct (proj1 (proj2 confluence_single) T1 T2 H Tf HU) as [V' [HV'1 HV'2] ].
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

(* normal form lemma for TyPi inversion *)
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
    + exists Ta, Sa. repeat split; try assumption.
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

(* normal form lemma for TyForall inversion *)
Lemma tyeval_preserves_form_all :
  forall K1 T1 T,
  <{{-/::K1,T1}}> ==>*ty T ->
  exists K2 T2,
  T = <{{-/::K2,T2}}> /\ (K1 ==>*ki K2) /\ (T1 ==>*ty T2).
Proof.
  intros. remember <{{-/::K1,T1}}> as S.
  generalize dependent HeqS. generalize dependent T1. generalize dependent K1.
  induction H; intros.
  - exists K1, T1; repeat split; try assumption; apply rt1n_refl.
  - rewrite HeqS in H. inversion H; subst.
    edestruct IHclos_refl_trans_1n as [Ka [Ta [HT3 [HKa HTa] ] ] ].
    + reflexivity.
    + exists Ka, Ta. repeat split; try assumption.
      * econstructor; eassumption.
      * econstructor; eassumption.
Qed.

Lemma invert_tyeq_all :
  forall K1 T1 K2 T2,
  <{{-/::K1,T1}}> ===ty <{{-/::K2,T2}}> ->
  (K1 ===ki K2) /\ (T1 ===ty T2).
Proof.
  intros. apply tyeq_implies_confluence in H as [U [H1 H2] ].
  apply tyeval_preserves_form_all in H1 as [UK [UT [HU [H11 H12] ] ] ].
  apply tyeval_preserves_form_all in H2 as [VK [VT [HV [H21 H22] ] ] ].
  subst U. inversion HV. subst VK VT. clear HV. split.
  - eapply kieq_trans; split; [ | apply kieq_sym ];
    apply clos_rst_rst1n, clos_rt_clos_rst, clos_rt1n_rt; eassumption.
  - eapply tyeq_trans; split; [ | apply tyeq_sym ];
    apply clos_rst_rst1n, clos_rt_clos_rst, clos_rt1n_rt; eassumption.
Qed.

(* replacing one context entry with a convertible type *)
Lemma context_conv_cons_kinding : forall Gamma T S S' K,
  <[[ Gamma |-- S \in * ]]> ->
  S ===ty S' ->
  <[[ Gamma ,: S |-- T \in K ]]> ->
  <[[ Gamma ,: S' |-- T \in K ]]>.
Proof.
  intros.
  replace T with (subst_Ty TyVar TmVar T) by (apply instId'_Ty).
  replace K with (subst_Ki TyVar TmVar K) by (apply instId'_Ki).
  eapply subst_kinding.
  - eassumption.
  - intros x S0 Hx. rewrite instId'_Ty.
    destruct x as [|x'].
    + inversion Hx; subst.
      eapply T_Conv.
      * apply T_Var. reflexivity.
      * apply ren_tyeq. apply tyeq_sym. assumption.
      * change <{| * |}> with (ren_Ki id Datatypes.S KiStar).
        apply weaken_tm_decl_kinding. assumption.
    + apply T_Var. rewrite tm_lookup_push_S in *. assumption.
  - intros X J HX. rewrite instId'_Ki.
    apply K_Var. rewrite ty_lookup_push in *. assumption.
Qed.

(* replacing one context entry with a convertible kind *)
Lemma context_conv_cons_ty_kinding : forall Gamma T K K' J,
  wf_kind Gamma K ->
  K ===ki K' ->
  <[[ Gamma ,:: K |-- T \in J ]]> ->
  <[[ Gamma ,:: K' |-- T \in J ]]>.
Proof.
  intros.
  replace T with (subst_Ty TyVar TmVar T) by (apply instId'_Ty).
  replace J with (subst_Ki TyVar TmVar J) by (apply instId'_Ki).
  eapply subst_kinding.
  - eassumption.
  - intros x S0 Hx. rewrite instId'_Ty.
    apply T_Var. rewrite tm_lookup_push_ty in *. assumption.
  - intros X J0 HX. rewrite instId'_Ki.
    destruct X as [|X'].
    + inversion HX; subst.
      eapply K_Conv.
      * apply K_Var. reflexivity.
      * apply ren_kieq. apply kieq_sym. assumption.
      * apply weaken_ty_decl_wf_kind. assumption.
    + apply K_Var. rewrite ty_lookup_push_ty_S in *. assumption.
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

Lemma invert_typing_tabs :
  forall Gamma K1 t1 T,
  <[ Gamma |-- \::K1, t1 \in T ]> ->
  forall K2 T2,
  T ===ty <{{-/::K2,T2}}> ->
  <[[ Gamma |-- -/::K2,T2 \in * ]]> ->
  (K1 ===ki K2) /\ wf_kind Gamma K1 /\
  <[ Gamma ,:: K1 |-- t1 \in T2 ]>.
Proof.
  intros Gamma K1 t1 T H.
  remember <{\::K1,t1}> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros Heqt K2 T2 Heq Hall.
  - inversion Heqt; subst.
    apply invert_tyeq_all in Heq as [HL HR].
    apply kinding_all_form in Hall as [HallK HallT].
    repeat split.
    + assumption.
    + assumption.
    + eapply T_Conv.
      * eassumption.
      * assumption.
      * eapply context_conv_cons_ty_kinding.
        { eassumption. }
        { apply kieq_sym. assumption. }
        { eassumption. }
  - apply IHhas_type.
    + assumption.
    + eapply tyeq_trans; split; eassumption.
    + assumption.
Qed.

Lemma step_implies_tmeval : forall t t', t --> t' -> t ==>tm t'.
Proof.
  intros t t' H. induction H.
  - eapply TMST_Red; try apply tmeval_refl. reflexivity.
  - constructor; [assumption | apply tmeval_refl].
  - constructor; [apply tmeval_refl | assumption].
  - eapply TMST_TRed; try apply tmeval_refl; try apply tyeval_refl. reflexivity.
  - constructor; [assumption | apply tyeval_refl].
Qed.

(* preservation *)
Theorem preservation :
  forall Gamma t T,
  <[ Gamma |-- t \in T ]> ->
  wf_ctx Gamma ->
  forall t',
  t --> t' ->
  <[ Gamma |-- t' \in T ]>.
Proof.
  intros Gamma t T H HW. induction H; intros t' Hstep.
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
  - inversion Hstep.
  - inversion Hstep; subst.
    + pose proof (regularity _ _ _ H HW) as Hall.
      eapply invert_typing_tabs in H as [HeqK [HwfK Ht] ].
      * eapply pop_subst_ty_has_type.
        { eassumption. }
        { eapply K_Conv.
          - eassumption.
          - apply kieq_sym. eassumption.
          - assumption. }
      * apply rst1n_refl.
      * assumption.
    + eapply T_TApp.
      * apply IHhas_type; assumption.
      * assumption.
      * reflexivity.
  - eapply T_Conv.
    + apply IHhas_type; assumption.
    + assumption.
    + assumption.
  - inversion Hstep.
Qed.

(* canonical forms (standard-form lemmas progress needs) *)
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

(* progress *)
Theorem progress :
  forall Gamma t T,
  (forall x, tm_lookup Gamma x = None) ->
  <[ Gamma |-- t \in T ]> ->
  value t \/ exists t', t --> t'.
Proof.
  intros Gamma t T HG H.
  generalize dependent HG.
  induction H; intros.
  - rewrite HG in H. discriminate H.
  - left. apply v_abs.
  - right. destruct (IHhas_type1 HG) as [Hv1 | [t1' Hs1] ].
    + destruct (IHhas_type2 HG) as [Hv2 | [t2' Hs2] ].
      * destruct Hv1;
        try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
        eexists. apply ST_AppAbs. assumption.
      * eexists. apply ST_App2; eassumption.
    + eexists. apply ST_App1. eassumption.
  - left. apply v_tyabs.
  - right. destruct (IHhas_type HG) as [Hv1 | [t1' Hs1] ].
    + destruct Hv1;
      try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
      eexists. apply ST_TAppAbs.
    + eexists. apply ST_TApp. eassumption.
  - apply IHhas_type. assumption.
  - left. apply v_unit.
Qed.
