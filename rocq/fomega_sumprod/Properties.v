From Stdlib Require Import List Relations.
From Common Require Import ListLemmas RelationLemmas.
From FomegaSumProd Require Export Definitions.
Require Import core unscoped.

(* Properties *)
(* Basic lemmas on type parallel reduction and equivalence *)
Definition typar_append := rt1n_append Ty type_par.

Lemma typar_refl :
  forall T, T ==> T.
Proof.
  induction T using Ty_ind2; constructor; try assumption.
  apply Forall_Forall2_diag. assumption.
Qed.

(* Renaming *)
Lemma ren_ty_ty_betared : forall T S xi_Ty,
  ren_Ty xi_Ty (ty_ty_betared T S) =
  ty_ty_betared (ren_Ty (upRen_Ty_Ty xi_Ty) T) (ren_Ty xi_Ty S).
Proof.
  intros. unfold ty_ty_betared. asolve.
Qed.

Lemma renTy_typar : forall T T',
  T ==> T' ->
  forall xi_Ty,
  (ren_Ty xi_Ty T) ==> (ren_Ty xi_Ty T').
Proof.
  intros T T' H. induction H using type_par_ind2; intros; simpl;
  try (constructor;
       try apply IHtype_par;
       try apply IHtype_par1;
       try apply IHtype_par2
    ).
  - subst S. eapply TYPAR_LamApp.
    + apply IHtype_par1.
    + apply IHtype_par2.
    + apply ren_ty_ty_betared.
  - eapply Forall2_map_lr; try eassumption.
    intros T T' [_ IH]. apply IH.
  - subst S. eapply TYPAR_ListAppList.
    + apply IHtype_par.
    + eapply Forall2_map_lr.
      * eassumption.
      * intros T T' [_ IH]. apply IH.
    + simpl. repeat (rewrite map_map). reflexivity.
Qed.

Lemma renTy_tyeq : forall T1 T2,
  T1 === T2 ->
  forall xi_Ty,
  (ren_Ty xi_Ty T1) === (ren_Ty xi_Ty T2).
Proof.
  intros T1 T2 H. induction H as [T | T1 T2 T3 H H0 IH]; intros.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply renTy_typar; eassumption.
    + apply IH.
Qed.

(* lookups in a context extended with a term or a type declaration *)
Lemma tm_lookup_tyshift : forall Gamma x,
  tm_lookup (map tyshift_decl Gamma) x = option_map (ren_Ty Datatypes.S) (tm_lookup Gamma x).
Proof.
  intros Gamma. induction Gamma as [|[K|T] Gamma' IH]; intros [|x]; asolve.
Qed.

Lemma ty_lookup_tyshift : forall Gamma X,
  ty_lookup (map tyshift_decl Gamma) X = ty_lookup Gamma X.
Proof.
  intros Gamma. induction Gamma as [|[K|T] Gamma' IH]; intros [|x]; asolve.
Qed.

Lemma tm_lookup_up_push : forall Gamma Gamma' xi_Ty xi_Tm T,
  (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi_Tm x) = Some (ren_Ty xi_Ty S)) ->
  forall x S,
    tm_lookup (Gamma ,: T) x = Some S ->
    tm_lookup (Gamma' ,: {ren_Ty xi_Ty T}) (upRen_Tm_Tm xi_Tm x)
    = Some (ren_Ty (upRen_Tm_Ty xi_Ty) S).
Proof.
  intros Gamma Gamma' xi_Ty xi_Tm T Hxi x S Hx.
  destruct x as [|x'].
  - inversion Hx. asolve.
  - simpl in Hx. asolve.
Qed.

Lemma ty_lookup_up_push : forall Gamma Gamma' xi_Ty T,
  (forall X K, ty_lookup Gamma X = Some K -> ty_lookup Gamma' (xi_Ty X) = Some K) ->
  forall X K,
    ty_lookup (Gamma ,: T) X = Some K ->
    ty_lookup (Gamma' ,: {ren_Ty xi_Ty T}) (upRen_Tm_Ty xi_Ty X) = Some K.
Proof.
  intros Gamma Gamma' xi_Ty T Hxi X K HX.
  simpl in HX. simpl. apply Hxi. assumption.
Qed.

Lemma tm_lookup_up_push_ty : forall Gamma Gamma' xi_Ty xi_Tm K,
  (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi_Tm x) = Some (ren_Ty xi_Ty S)) ->
  forall x S,
    tm_lookup (Gamma ,:: K) x = Some S ->
    tm_lookup (Gamma' ,:: K) (upRen_Ty_Tm xi_Tm x)
    = Some (ren_Ty (upRen_Ty_Ty xi_Ty) S).
Proof.
  intros Gamma Gamma' xi_Ty xi_Tm K Hxi x S Hx.
  simpl in Hx. rewrite tm_lookup_tyshift in Hx.
  destruct (tm_lookup Gamma x) as [S1|] eqn:EqG; try discriminate.
  inversion Hx.
  simpl. rewrite tm_lookup_tyshift. asolve.
  rewrite (Hxi x S1 EqG). asolve.
Qed.

Lemma ty_lookup_up_push_ty : forall Gamma Gamma' xi_Ty K,
  (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' (xi_Ty X) = Some J) ->
  forall X J,
    ty_lookup (Gamma ,:: K) X = Some J ->
    ty_lookup (Gamma' ,:: K) (upRen_Ty_Ty xi_Ty X) = Some J.
Proof.
  intros Gamma Gamma' xi_Ty K Hxi X J HX.
  destruct X as [|X'].
  - inversion HX. asolve.
  - simpl in HX. rewrite ty_lookup_tyshift in HX.
    asolve. rewrite ty_lookup_tyshift. apply Hxi. assumption.
Qed.

Lemma ren_kinding_typing :
  (forall Gamma T K,
   <[[ Gamma |-- T \in K ]]> ->
   forall Gamma' xi_Ty,
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' (xi_Ty X) = Some J) ->
   <[[ Gamma' |-- {ren_Ty xi_Ty T} \in K ]]>)
  /\
  (forall Gamma t T,
   <[ Gamma |-- t \in T ]> ->
   forall Gamma' xi_Ty xi_Tm,
   (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi_Tm x) = Some (ren_Ty xi_Ty S)) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' (xi_Ty X) = Some J) ->
   <[ Gamma' |-- {ren_Tm xi_Ty xi_Tm t} \in {ren_Ty xi_Ty T} ]>).
Proof.
  assert (HK : forall Gamma T K,
    <[[ Gamma |-- T \in K ]]> ->
    forall Gamma' xi_Ty,
    (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' (xi_Ty X) = Some J) ->
    <[[ Gamma' |-- {ren_Ty xi_Ty T} \in K ]]>).
  { intros Gamma T K H.
    induction H using kinding_ind2; intros Gamma' xi_Ty HD; simpl.
    - apply K_TVar. apply HD. assumption.
    - apply K_Abs. apply IHkinding. apply ty_lookup_up_push_ty. assumption.
    - eapply K_App.
      + apply IHkinding1. assumption.
      + apply IHkinding2. assumption.
    - apply K_Arr.
      + apply IHkinding1. assumption.
      + apply IHkinding2. assumption.
    - apply K_All. apply IHkinding. apply ty_lookup_up_push_ty. assumption.
    - apply K_List.
      eapply Forall_map_l; try eassumption.
      intros T [_ IH]. apply IH. assumption.
    - eapply K_ListApp.
      + apply IHkinding1. assumption.
      + apply IHkinding2. assumption.
    - apply K_Prod. apply IHkinding. assumption.
    - apply K_Sum. apply IHkinding. assumption.
    - apply K_Unit. }
  split.
  - assumption.
  - intros Gamma t T H.
    induction H using typing_ind2; intros Gamma' xi_Ty xi_Tm Hxi HD; simpl.
    + apply T_Var. apply Hxi. assumption.
    + apply T_Abs.
      * eapply HK; eassumption.
      * apply IHtyping.
        { apply tm_lookup_up_push. assumption. }
        { apply ty_lookup_up_push. assumption. }
    + eapply T_App.
      * apply IHtyping1; assumption.
      * apply IHtyping2; assumption.
    + subst GammaS. eapply T_TAbs; try reflexivity.
      apply IHtyping.
      * apply tm_lookup_up_push_ty. assumption.
      * apply ty_lookup_up_push_ty. assumption.
    + subst T1'. eapply T_TApp.
      * apply IHtyping; assumption.
      * apply ren_ty_ty_betared.
      * eapply HK; eassumption.
    + eapply T_Conv.
      * apply IHtyping; assumption.
      * apply renTy_tyeq. assumption.
      * eapply HK; eassumption.
    + apply T_Tuple.
      eapply Forall2_map_lr; try eassumption.
      intros t T [_ IH]. apply IH; assumption.
    + eapply T_Proj.
      * apply IHtyping; assumption.
      * rewrite nth_error_map. rewrite H0. reflexivity.
    + eapply T_Inj.
      * apply IHtyping; assumption.
      * rewrite nth_error_map. rewrite H0. reflexivity.
      * apply (HK _ _ _ H1). assumption.
    + eapply T_Case.
      * apply IHtyping; assumption.
      * eapply Forall2_map_lr; try eassumption.
        intros t Ti [_ IH]. apply IH; assumption.
      * eapply HK; eassumption.
    + apply T_Unit.
Qed.

Definition renTy_kinding := proj1 ren_kinding_typing.
Definition ren_typing := proj2 ren_kinding_typing.

(* weakening by one declaration *)
Lemma weaken_tm_ren_kinding : forall Gamma T K S,
  <[[ Gamma |-- T \in K ]]> ->
  <[[ Gamma ,: S |-- T \in K ]]>.
Proof.
  intros Gamma T K S H.
  rewrite <- (rinstId'_Ty T). eapply renTy_kinding.
  - eassumption.
  - intros X J HX. simpl. change (id X) with X. assumption.
Qed.

Lemma weaken_tm_ren_typing : forall Gamma t T S,
  <[ Gamma |-- t \in T ]> ->
  <[ Gamma ,: S |-- {ren_Tm id Datatypes.S t} \in T ]>.
Proof.
  intros Gamma t T S H.
  rewrite <- (rinstId'_Ty T). eapply ren_typing.
  - eassumption.
  - intros y T' Hy. simpl. rewrite rinstId'_Ty. assumption.
  - intros X J HX. simpl. change (id X) with X. assumption.
Qed.

Lemma weaken_ty_ren_kinding : forall Gamma T K J,
  <[[ Gamma |-- T \in K ]]> ->
  <[[ Gamma ,:: J |-- {ren_Ty Datatypes.S T} \in K ]]>.
Proof.
  intros Gamma T K J H.
  eapply renTy_kinding.
  - eassumption.
  - intros X J' HX. simpl. rewrite ty_lookup_tyshift. assumption.
Qed.

Lemma weaken_ty_ren_typing : forall Gamma t T J T',
  <[ Gamma |-- t \in T ]> ->
  T' = ren_Ty Datatypes.S T ->
  <[ Gamma ,:: J |-- {ren_Tm Datatypes.S id t} \in T' ]>.
Proof.
  intros Gamma t T J T' H HT. subst T'.
  eapply ren_typing.
  - eassumption.
  - intros y T' Hy. simpl. rewrite tm_lookup_tyshift.
    change (id y) with y. rewrite Hy. reflexivity.
  - intros X J' HX. simpl. rewrite ty_lookup_tyshift. assumption.
Qed.

(* Substitution *)
Lemma subst_ty_ty_betared : forall T S sigma_Ty,
  subst_Ty sigma_Ty (ty_ty_betared T S) =
  ty_ty_betared (subst_Ty (up_Ty_Ty sigma_Ty) T) (subst_Ty sigma_Ty S).
Proof.
  intros. unfold ty_ty_betared. asolve.
Qed.

Lemma tysubst_preserves_typar :
  forall T T',
  T ==> T' ->
  forall sigma_Ty,
  (subst_Ty sigma_Ty T) ==> (subst_Ty sigma_Ty T').
Proof.
  intros T T' H. induction H using type_par_ind2; intros; simpl;
  try (constructor;
       try apply IHtype_par;
       try apply IHtype_par1;
       try apply IHtype_par2
    ).
  - apply typar_refl.
  - subst S. eapply TYPAR_LamApp.
    + apply IHtype_par1.
    + apply IHtype_par2.
    + apply subst_ty_ty_betared.
  - eapply Forall2_map_lr; try eassumption.
    intros T T' [_ IH]. apply IH.
  - subst S. eapply TYPAR_ListAppList.
    + apply IHtype_par.
    + eapply Forall2_map_lr; try eassumption.
      intros T T' [_ IH]. apply IH.
    + simpl. repeat (rewrite map_map). reflexivity.
Qed.

Lemma tysubst_preserves_tyeq :
  forall T1 T2,
  T1 === T2 ->
  forall sigma_Ty,
  (subst_Ty sigma_Ty T1) === (subst_Ty sigma_Ty T2).
Proof.
  intros T1 T2 H. induction H as [T | T1 T2 T3 H H0 IH]; intros.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply tysubst_preserves_typar; eassumption.
    + apply IH.
Qed.

Lemma tm_lookup_subst_push : forall Gamma Gamma' sigma_Ty sigma_Tm T,
  (forall x S, tm_lookup Gamma x = Some S ->
   <[ Gamma' |-- {sigma_Tm x} \in {subst_Ty sigma_Ty S} ]>) ->
  forall x S,
    tm_lookup (Gamma ,: T) x = Some S ->
    <[ Gamma' ,: {subst_Ty sigma_Ty T} |-- {up_Tm_Tm sigma_Tm x}
       \in {subst_Ty (up_Tm_Ty sigma_Ty) S} ]>.
Proof.
  intros Gamma Gamma' sigma_Ty sigma_Tm T Hsig x S Hx.
  destruct x as [|x'].
  - inversion Hx. asolve. apply T_Var. asolve.
  - simpl in Hx. asolve.
    apply weaken_tm_ren_typing. apply Hsig. assumption.
Qed.

Lemma ty_lookup_subst_push : forall Gamma Gamma' sigma_Ty T,
  (forall X K, ty_lookup Gamma X = Some K ->
   <[[ Gamma' |-- {sigma_Ty X} \in K ]]>) ->
  forall X K,
    ty_lookup (Gamma ,: T) X = Some K ->
    <[[ Gamma' ,: {subst_Ty sigma_Ty T} |-- {up_Tm_Ty sigma_Ty X} \in K ]]>.
Proof.
  intros Gamma Gamma' sigma_Ty T Hsig X K HX.
  simpl in HX. asolve.
  apply weaken_tm_ren_kinding. apply Hsig. assumption.
Qed.

Lemma tm_lookup_subst_push_ty : forall Gamma Gamma' sigma_Ty sigma_Tm K,
  (forall x S, tm_lookup Gamma x = Some S ->
   <[ Gamma' |-- {sigma_Tm x} \in {subst_Ty sigma_Ty S} ]>) ->
  forall x S,
    tm_lookup (Gamma ,:: K) x = Some S ->
    <[ Gamma' ,:: K |-- {up_Ty_Tm sigma_Tm x} \in {subst_Ty (up_Ty_Ty sigma_Ty) S} ]>.
Proof.
  intros Gamma Gamma' sigma_Ty sigma_Tm K Hsig x S Hx.
  simpl in Hx. rewrite tm_lookup_tyshift in Hx.
  destruct (tm_lookup Gamma x) as [S1|] eqn:EqG; try discriminate.
  inversion Hx.
  eapply weaken_ty_ren_typing.
  - eapply Hsig. eassumption.
  - asolve.
Qed.

Lemma ty_lookup_subst_push_ty : forall Gamma Gamma' sigma_Ty K,
  (forall X J, ty_lookup Gamma X = Some J ->
   <[[ Gamma' |-- {sigma_Ty X} \in J ]]>) ->
  forall X J,
    ty_lookup (Gamma ,:: K) X = Some J ->
    <[[ Gamma' ,:: K |-- {up_Ty_Ty sigma_Ty X} \in J ]]>.
Proof.
  intros Gamma Gamma' sigma_Ty K Hsig X J HX.
  destruct X as [|X'].
  - inversion HX. asolve. apply K_TVar. asolve.
  - simpl in HX. rewrite ty_lookup_tyshift in HX.
    apply weaken_ty_ren_kinding. apply Hsig. assumption.
Qed.

Lemma subst_kinding_typing :
  (forall Gamma T K,
   <[[ Gamma |-- T \in K ]]> ->
   forall Gamma' sigma_Ty,
   (forall X J, ty_lookup Gamma X = Some J ->
    <[[ Gamma' |-- {sigma_Ty X} \in J ]]>) ->
   <[[ Gamma' |-- {subst_Ty sigma_Ty T} \in K ]]>)
  /\
  (forall Gamma t T,
   <[ Gamma |-- t \in T ]> ->
   forall Gamma' sigma_Ty sigma_Tm,
   (forall x S, tm_lookup Gamma x = Some S ->
    <[ Gamma' |-- {sigma_Tm x} \in {subst_Ty sigma_Ty S} ]>) ->
   (forall X J, ty_lookup Gamma X = Some J ->
    <[[ Gamma' |-- {sigma_Ty X} \in J ]]>) ->
   <[ Gamma' |-- {subst_Tm sigma_Ty sigma_Tm t} \in {subst_Ty sigma_Ty T} ]>).
Proof.
  assert (HK : forall Gamma T K,
    <[[ Gamma |-- T \in K ]]> ->
    forall Gamma' sigma_Ty,
    (forall X J, ty_lookup Gamma X = Some J ->
     <[[ Gamma' |-- {sigma_Ty X} \in J ]]>) ->
    <[[ Gamma' |-- {subst_Ty sigma_Ty T} \in K ]]>).
  { intros Gamma T K H.
    induction H using kinding_ind2; intros Gamma' sigma_Ty HD; simpl.
    - apply HD. assumption.
    - apply K_Abs. apply IHkinding. apply ty_lookup_subst_push_ty. assumption.
    - eapply K_App.
      + apply IHkinding1. assumption.
      + apply IHkinding2. assumption.
    - apply K_Arr.
      + apply IHkinding1. assumption.
      + apply IHkinding2. assumption.
    - apply K_All. apply IHkinding. apply ty_lookup_subst_push_ty. assumption.
    - apply K_List.
      eapply Forall_map_l; try eassumption.
      intros T [_ IH]. apply IH. assumption.
    - eapply K_ListApp.
      + apply IHkinding1. assumption.
      + apply IHkinding2. assumption.
    - apply K_Prod. apply IHkinding. assumption.
    - apply K_Sum. apply IHkinding. assumption.
    - apply K_Unit. }
  split.
  - assumption.
  - intros Gamma t T H.
    induction H using typing_ind2; intros Gamma' sigma_Ty sigma_Tm Hsig HD; simpl.
    + apply Hsig. assumption.
    + apply T_Abs.
      * eapply HK; eassumption.
      * replace (subst_Ty sigma_Ty T2) with (subst_Ty (up_Tm_Ty sigma_Ty) T2) by asolve.
        apply IHtyping.
        { apply tm_lookup_subst_push. assumption. }
        { apply ty_lookup_subst_push. assumption. }
    + eapply T_App.
      * apply IHtyping1; assumption.
      * apply IHtyping2; assumption.
    + subst GammaS. eapply T_TAbs; try reflexivity.
      apply IHtyping.
      * apply tm_lookup_subst_push_ty. assumption.
      * apply ty_lookup_subst_push_ty. assumption.
    + subst T1'. eapply T_TApp.
      * apply IHtyping; assumption.
      * apply subst_ty_ty_betared.
      * eapply HK; eassumption.
    + eapply T_Conv.
      * apply IHtyping; assumption.
      * apply tysubst_preserves_tyeq. assumption.
      * eapply HK; eassumption.
    + apply T_Tuple.
      eapply Forall2_map_lr; try eassumption.
      intros t T [_ IH]. apply IH; assumption.
    + eapply T_Proj.
      * apply IHtyping; assumption.
      * rewrite nth_error_map. rewrite H0. reflexivity.
    + eapply T_Inj.
      * apply IHtyping; assumption.
      * rewrite nth_error_map. rewrite H0. reflexivity.
      * apply (HK _ _ _ H1). assumption.
    + eapply T_Case.
      * apply IHtyping; assumption.
      * eapply Forall2_map_lr; try eassumption.
        intros t Ti [_ IH]. apply IH; assumption.
      * eapply HK; eassumption.
    + apply T_Unit.
Qed.

Definition tysubst_preserves_kinding := proj1 subst_kinding_typing.
Definition subst_typing := proj2 subst_kinding_typing.

Lemma tysubst_typar_lemma :
  forall T T',
  T ==> T' ->
  forall sigma_Ty sigma_Ty',
  (forall n, (sigma_Ty n) ==> (sigma_Ty' n)) ->
  subst_Ty sigma_Ty T ==> subst_Ty sigma_Ty' T'.
Proof.
  intros T T' H. induction H using type_par_ind2; intros sigma_Ty sigma_Ty' Hsig; simpl.
  - apply Hsig.
  - constructor.
  - constructor. apply IHtype_par. intros [|n].
    + constructor.
    + apply renTy_typar. apply Hsig.
  - constructor; [apply IHtype_par1 | apply IHtype_par2]; assumption.
  - subst S. eapply TYPAR_LamApp; [ | | apply subst_ty_ty_betared ].
    + apply IHtype_par1. intros [|n].
      * constructor.
      * apply renTy_typar. apply Hsig.
    + apply IHtype_par2. assumption.
  - constructor; [apply IHtype_par1 | apply IHtype_par2]; assumption.
  - constructor. apply IHtype_par. intros [|n].
    + constructor.
    + apply renTy_typar. apply Hsig.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros T T' [_ IH]. apply IH. assumption.
  - constructor; [apply IHtype_par1 | apply IHtype_par2]; assumption.
  - subst S. eapply TYPAR_ListAppList.
    + apply IHtype_par. eassumption.
    + eapply Forall2_map_lr; try eassumption.
      intros T T' [_ IH]. apply IH. eassumption.
    + simpl. repeat (rewrite map_map). reflexivity.
  - constructor. apply IHtype_par. assumption.
  - constructor. apply IHtype_par. assumption.
Qed.

(* Regularity *)
Lemma regularity :
  forall Gamma t T,
  <[ Gamma |-- t \in T ]> ->
  wf Gamma ->
  <[[ Gamma |-- T \in * ]]>.
Proof.
  intros Gamma t T H.
  induction H using typing_ind2; intros HW.
  - eapply HW. eassumption.
  - apply K_Arr.
    + assumption.
    + rewrite <- (rinstId'_Ty T2). eapply renTy_kinding.
      * apply IHtyping. intros [|x] U HU; simpl in HU.
        { inversion HU; subst. apply weaken_tm_ren_kinding. assumption. }
        { apply weaken_tm_ren_kinding. eapply HW. eassumption. }
      * intros X J HX. assumption.
  - apply IHtyping1 in HW. inversion HW. assumption.
  - subst GammaS. apply K_All. apply IHtyping. intros x U HU.
    simpl in HU. rewrite tm_lookup_tyshift in HU.
    destruct (tm_lookup Gamma x) as [V|] eqn:EqG; try discriminate.
    inversion HU. apply weaken_ty_ren_kinding. eapply HW. eassumption.
  - apply IHtyping in HW. inversion HW. subst T1'.
    unfold ty_ty_betared. eapply tysubst_preserves_kinding.
    + eassumption.
    + intros [|X] J HJ; simpl in HJ.
      * inversion HJ; subst. assumption.
      * rewrite ty_lookup_tyshift in HJ. apply K_TVar. assumption.
  - assumption.
  - apply K_Prod. apply K_List.
    eapply Forall2_Forall_r; try eassumption.
    intros t T [_ IH]. apply IH. assumption.
  - apply IHtyping in HW. inversion HW. inversion H3.
    eapply Forall_nth_error in H7; eassumption.
  - assumption.
  - assumption.
  - apply K_Unit.
Qed.

(* Confluence *)
Lemma tytybetared_typar_lemma :
  forall T1 T1' T2 T2',
    (T1 ==> T1') ->
    (T2 ==> T2') ->
    ty_ty_betared T1 T2 ==> ty_ty_betared T1' T2'.
Proof.
  intros. unfold ty_ty_betared. apply tysubst_typar_lemma.
  - assumption.
  - intros [|n]; simpl.
    + assumption.
    + constructor.
Qed.

Lemma confluence_single :
  forall T1 T2,
    T1 ==> T2 ->
    forall T3, T1 ==> T3 ->
    exists T4, (T2 ==> T4) /\ (T3 ==> T4).
Proof.
  intros T1 T2 HT.
  induction HT using type_par_ind2; intros T3 HU;
  try (inversion HU; eexists; split; constructor; fail).
  - inversion HU. apply IHHT in H2 as [V' [IHT IHU ] ].
    eexists. split; constructor; eassumption.
  - inversion HU.
    + apply IHHT1 in H1 as [V1 [IH11 IH12] ].
      apply IHHT2 in H3 as [V2 [IH21 IH22] ].
      eexists. split; apply TYPAR_App; eassumption.
    + subst T3.
      rename S into T3, T1'0 into U11, T2'0 into U2, T0 into T11.
      assert (HT1': T1 ==> <{{ \:: K, U11 }}>); subst T1.
      { constructor. assumption. }
      inversion HT1. rename T2'0 into S11. subst T1'.
      apply IHHT1 in HT1' as [V1 [IH11 IH12] ].
      apply IHHT2 in H2 as [V2 [IH21 IH22] ].
      inversion IH11. rename T2'0 into V11. subst V1.
      exists (ty_ty_betared V11 V2). split.
      * eapply TYPAR_LamApp; try eassumption. reflexivity.
      * inversion IH12.
        apply tytybetared_typar_lemma; assumption.
  - inversion HU.
    + subst S.
      rename T1'0 into U1, T2'0 into U2, T1 into T11, T1' into S11.
      inversion H2. rename T2'0 into U11. subst U1.
      apply IHHT1 in H7 as [V11 [IH11 IH12] ].
      apply IHHT2 in H4 as [V2 [IH21 IH22] ].
      exists (ty_ty_betared V11 V2). split.
      * apply tytybetared_typar_lemma; assumption.
      * eapply TYPAR_LamApp; try eassumption. reflexivity.
    + rename T1'0 into U1, T2'0 into U2.
      apply IHHT1 in H3 as [V1 [IH11 IH12] ].
      apply IHHT2 in H5 as [V2 [IH21 IH22] ].
      exists (ty_ty_betared V1 V2). split.
      * subst S. apply tytybetared_typar_lemma; assumption.
      * subst T3. apply tytybetared_typar_lemma; assumption.
  - inversion HU.
    apply IHHT1 in H1 as [V1 [IH11 IH12] ].
    apply IHHT2 in H3 as [V2 [IH21 IH22] ].
    eexists. split; apply TYPAR_Arr; eassumption.
  - inversion HU.
    apply IHHT in H2 as [V [IH1 IH2] ].
    eexists. split; apply TYPAR_Scheme; eassumption.
  - inversion HU. rename Ts'0 into Us.
    assert (HV : exists Vs, Forall2 type_par Ts' Vs /\ Forall2 type_par Us Vs).
    + eapply Forall2_confluence.
      * apply H.
      * apply H1.
      * intros T S1 S2 [_ IH] HS2. apply IH. assumption.
    + destruct HV as [Vs [HV1 HV2] ]. eexists. split;
      apply TYPAR_List; eassumption.
  - inversion HU.
    + apply IHHT1 in H1 as [V1 [IH11 IH12] ].
      apply IHHT2 in H3 as [V2 [IH21 IH22] ].
      eexists. split; apply TYPAR_ListApp; eassumption.
    + subst T2 T3. rename T1'0 into U1, Ts' into Us.
      apply IHHT1 in H1 as [V1 [IH11 IH12] ].
      apply TYPAR_List in H2.
      apply IHHT2 in H2 as [V2 [IH21 IH22] ].
      inversion HT2. rename Ts' into Ws. subst T2'.
      inversion IH22. rename Ts' into Vs. subst V2.
      inversion IH21. eexists. split.
      * eapply TYPAR_ListAppList; [eassumption | eassumption | reflexivity].
      * apply TYPAR_List. eapply Forall2_map_lr; [eassumption | ].
        intros U V HUV. apply TYPAR_App; assumption.
  - subst S. inversion HU.
    + subst T3. rename T1'0 into U1.
      inversion H4. rename Ts'0 into Us. subst T2'.
      apply IHHT in H2 as [V1 [IH11 IH12] ].
      assert (HV : exists Vs, Forall2 type_par Ts' Vs /\ Forall2 type_par Us Vs).
      * eapply Forall2_confluence; [apply H | apply H5 | ].
        intros T S1 S2 [_ IH] HS2. apply IH. assumption.
      * destruct HV as [Vs [HV1 HV2] ]. eexists. split.
        { apply TYPAR_List. eapply Forall2_map_lr; try eassumption.
          intros U V HUV. apply TYPAR_App; eassumption. }
        { eapply TYPAR_ListAppList; [eassumption | eassumption | reflexivity]. }
    + subst T3. rename T1'0 into U1, Ts'0 into Us.
      apply IHHT in H2 as [V1 [IH11 IH12] ].
      assert (HV : exists Vs, Forall2 type_par Ts' Vs /\ Forall2 type_par Us Vs).
      * eapply Forall2_confluence; [apply H | apply H3 | ].
        intros T S1 S2 [_ IH] HS2. apply IH. assumption.
      * destruct HV as [Vs [HV1 HV2] ].
        eexists. split;
        apply TYPAR_List; eapply Forall2_map_lr; try eassumption;
        intros U V HUV; apply TYPAR_App; eassumption.
  - inversion HU.
    apply IHHT in H0 as [V [IH1 IH2] ].
    eexists. split; apply TYPAR_Prod; eassumption.
  - inversion HU.
    apply IHHT in H0 as [V [IH1 IH2] ].
    eexists. split; apply TYPAR_Sum; eassumption.
Qed.


Lemma confluence_multi_single :
  forall T1 T2 T3,
  (T1 ==>* T2) /\ (T1 ==> T3) ->
  exists T4, (T2 ==> T4) /\ (T3 ==>* T4).
Proof.
  intros. destruct H as [HT HU].
  generalize dependent T3. induction HT as [T1 | T1 T2 T3 H HT IHHT]; intros Tf HU.
  - exists Tf. split.
    + assumption.
    + constructor.
  - assert (HV' : exists V', (T2 ==> V') /\ (Tf ==> V')).
    + eapply confluence_single; eassumption.
    + destruct HV' as [V' [HV'1 HV'2] ].
      apply IHHT in HV'1 as [V0 [HV'11 HV'12] ].
      exists V0. split.
      * assumption.
      * econstructor; eassumption.
Qed.

Lemma tyeq_implies_confluence :
  forall T1 T2,
    (T1 === T2) ->
    exists T3, (T1 ==>* T3) /\ (T2 ==>* T3).
Proof.
  intros. induction H as [T | T1 T2 T3 H H0 IH].
  - exists T. split; constructor.
  - destruct IH as [U' [IH2 IH3] ].
    destruct H.
    + exists U'. split.
      * econstructor; eassumption.
      * assumption.
    + assert (exists V, (U' ==> V) /\ (T1 ==>* V)).
      * eapply confluence_multi_single. split; [apply IH2 | assumption].
      * destruct H1 as [V [HU HT3] ]. exists V. split; try assumption.
        eapply typar_append. split; eassumption.
Qed.

(* TmAbs invesion *)
Lemma typar_preserves_type_form_fun :
  forall T1 T2 T,
  <{{ T1 -> T2 }}> ==>* T ->
  exists T1' T2',
  T = <{{ T1' -> T2' }}> /\ (T1 ==>* T1') /\ (T2 ==>* T2').
Proof.
  intros. remember <{{ T1 -> T2 }}> as S.
  generalize dependent HeqS. generalize dependent T2. generalize dependent T1.
  induction H; intros.
  - exists T1, T2; repeat split; try assumption; apply rt1n_refl.
  - rewrite HeqS in H. inversion H; subst.
    edestruct IHclos_refl_trans_1n as [T1'' [T2'' [HT3 [HT1 HT2] ] ] ].
    + reflexivity.
    + exists T1'', T2''. repeat split; try assumption.
      * econstructor; eassumption.
      * econstructor; eassumption.
Qed.

Lemma invert_tyeq_fun :
  forall T1 S1 T2 S2,
  <{{ T1 -> S1 }}> === <{{ T2 -> S2 }}> ->
  (T1 === T2) /\ (S1 === S2).
Proof.
  intros. apply tyeq_implies_confluence in H as [U [H1 H2] ].
  apply typar_preserves_type_form_fun in H1 as [UT [US [HU [H11 H12] ] ] ].
  apply typar_preserves_type_form_fun in H2 as [VT [VS [HV [H21 H22] ] ] ].
  subst U. inversion HV. subst VT VS. clear HV. split;
  eapply clos_rst1n_trans; [ | apply clos_rst1n_sym | | apply clos_rst1n_sym ];
  apply clos_rst_rst1n, clos_rt_clos_rst, clos_rt1n_rt; eassumption.
Qed.

Lemma invert_typing_abs :
  forall Gamma T1 t1 T,
  <[ Gamma |-- \:T1, t1 \in T ]> ->
  forall T2 S2,
  T === <{{ T2 -> S2 }}> ->
  <[[ Gamma |-- T2 -> S2 \in * ]]> ->
  (T1 === T2) /\ <[[ Gamma |-- T1 \in * ]]> /\ <[ Gamma ,: T1 |-- t1 \in S2 ]>.
Proof.
  intros Gamma T1 t1 T H.
  remember <{ \:T1, t1 }> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros.
  - apply invert_tyeq_fun in H1 as [Hl Hr].
    inversion Heqt. subst. repeat split.
    + assumption.
    + assumption.
    + inversion H2. subst. eapply T_Conv.
      * eassumption.
      * assumption.
      * apply weaken_tm_ren_kinding. assumption.
  - apply IHtyping.
    + assumption.
    + eapply clos_rst1n_trans; eassumption.
    + assumption.
Qed.

(* TmTAbs inversion *)
Lemma typar_preserves_type_form_all :
  forall K T2 T,
  <{{ -/::K, T2 }}> ==>* T ->
  exists T2',
  T = <{{ -/::K, T2' }}> /\ (T2 ==>* T2').
Proof.
  intros. remember <{{ -/::K, T2 }}> as S.
  generalize dependent HeqS. generalize dependent T2.
  induction H; intros.
  - exists T2. repeat split; try assumption; apply rt1n_refl.
  - rewrite HeqS in H. inversion H; subst.
    edestruct IHclos_refl_trans_1n as [T2'' [HT3 HT2] ].
    + reflexivity.
    + exists T2''. split.
      * assumption.
      * econstructor; eassumption.
Qed.

Lemma invert_tyeq_all :
  forall K1 T1 K2 T2,
  <{{ -/::K1, T1 }}> === <{{ -/::K2, T2 }}> ->
  K1 = K2 /\ (T1 === T2).
Proof.
  intros. apply tyeq_implies_confluence in H as [U [H1 H2] ].
  apply typar_preserves_type_form_all in H1 as [UT [HU H12] ].
  apply typar_preserves_type_form_all in H2 as [VT [HV H22] ].
  subst U. inversion HV. subst VT K2. clear HV. split.
  - reflexivity.
  - eapply clos_rst1n_trans; [ | apply clos_rst1n_sym ];
    apply clos_rst_rst1n, clos_rt_clos_rst, clos_rt1n_rt; eassumption.
Qed.

Lemma invert_typing_tyabs :
  forall Gamma K1 t1 T,
  <[ Gamma |-- \::K1, t1 \in T ]> ->
  forall K2 T2,
  T === <{{ -/::K2, T2 }}> ->
  <[[ Gamma |-- -/::K2, T2 \in * ]]> ->
  K1 = K2 /\ <[ Gamma ,:: K1 |-- t1 \in T2 ]>.
Proof.
  intros Gamma K1 t1 T H.
  remember <{ \::K1, t1 }> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros.
  - inversion Heqt. apply invert_tyeq_all in H1 as [HK HT].
    subst. split.
    + reflexivity.
    + inversion H2. subst. eapply T_Conv; eassumption.
  - apply IHtyping.
    + assumption.
    + eapply clos_rst1n_trans; eassumption.
    + assumption.
Qed.

(* TmTuple and TmInj inversion *)
Lemma Forall2_typar_tyeq : forall Ss Ts Us,
  Forall2 (clos_refl_trans_1n Ty type_par) Ss Us ->
  Forall2 (clos_refl_trans_1n Ty type_par) Ts Us ->
  Forall2 type_eq Ss Ts.
Proof.
  intros Ss Ts Us H1. generalize dependent Ts.
  induction H1; intros Ts H2.
  - inversion H2. constructor.
  - inversion H2; subst. constructor.
    + eapply clos_rst1n_trans; [ | apply clos_rst1n_sym ];
      apply clos_rst_rst1n, clos_rt_clos_rst, clos_rt1n_rt; eassumption.
    + apply IHForall2. assumption.
Qed.

Lemma typar_preserves_type_form_list :
  forall Ts T,
  <{{ {TyList Ts} }}> ==>* T ->
  exists Ts',
  T = <{{ {TyList Ts'} }}> /\ Forall2 (clos_refl_trans_1n Ty type_par) Ts Ts'.
Proof.
  intros. remember <{{ {TyList Ts} }}> as S.
  generalize dependent HeqS. generalize dependent Ts.
  induction H; intros.
  - exists Ts. split.
    + assumption.
    + apply Forall2_refl. intros. apply rt1n_refl.
  - rewrite HeqS in H. inversion H; subst.
    edestruct IHclos_refl_trans_1n as [Ts'' [HT HTs] ].
    + reflexivity.
    + exists Ts''. split.
      * assumption.
      * eapply Forall2_trans.
        { eassumption. }
        { eassumption. }
        { intros. econstructor; eassumption. }
Qed.

Lemma typar_preserves_type_form_prod :
  forall T1 T,
  <{{ Prod T1 }}> ==>* T ->
  exists T1',
  T = <{{ Prod T1' }}> /\ (T1 ==>* T1').
Proof.
  intros. remember <{{ Prod T1 }}> as S.
  generalize dependent HeqS. generalize dependent T1.
  induction H; intros.
  - exists T1. split.
    + assumption.
    + apply rt1n_refl.
  - rewrite HeqS in H. inversion H; subst.
    edestruct IHclos_refl_trans_1n as [T1'' [HT HT1] ].
    + reflexivity.
    + exists T1''. split.
      * assumption.
      * econstructor; eassumption.
Qed.

Lemma invert_tyeq_prod :
  forall Ss Ts,
  <{{ Prod {TyList Ss} }}> === <{{ Prod {TyList Ts} }}> ->
  Forall2 type_eq Ss Ts.
Proof.
  intros. apply tyeq_implies_confluence in H as [U [H1 H2] ].
  apply typar_preserves_type_form_prod in H1 as [U1 [HU H1'] ].
  apply typar_preserves_type_form_prod in H2 as [V1 [HV H2'] ].
  subst U. inversion HV. subst V1. clear HV.
  apply typar_preserves_type_form_list in H1' as [Us [HU1 H1''] ].
  apply typar_preserves_type_form_list in H2' as [Vs [HV1 H2''] ].
  subst U1. inversion HV1. subst Vs. clear HV1.
  eapply Forall2_typar_tyeq; eassumption.
Qed.

Lemma invert_typing_tuple :
  forall Gamma ts T,
  <[ Gamma |-- tuple ts \in T ]> ->
  forall Ts,
  T === <{{ Prod {TyList Ts} }}> ->
  <[[ Gamma |-- Prod {TyList Ts} \in * ]]> ->
  Forall2 (typing Gamma) ts Ts.
Proof.
  intros Gamma ts T H.
  remember <{ tuple ts }> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros.
  - apply IHtyping.
    + assumption.
    + eapply clos_rst1n_trans; eassumption.
    + assumption.
  - inversion Heqt. subst.
    apply invert_tyeq_prod in H0. inversion H1. inversion H4. subst.
    eapply Forall2_trans.
    + eassumption.
    + apply Forall2_Forall_r_and; eassumption.
    + intros t T1 T2 Ht [HT HK]. eapply T_Conv; eassumption.
Qed.

Lemma typar_preserves_type_form_sum :
  forall T1 T,
  <{{ Sum T1 }}> ==>* T ->
  exists T1',
  T = <{{ Sum T1' }}> /\ (T1 ==>* T1').
Proof.
  intros. remember <{{ Sum T1 }}> as S.
  generalize dependent HeqS. generalize dependent T1.
  induction H; intros.
  - exists T1. split.
    + assumption.
    + apply rt1n_refl.
  - rewrite HeqS in H. inversion H; subst.
    edestruct IHclos_refl_trans_1n as [T1'' [HT HT1] ].
    + reflexivity.
    + exists T1''. split.
      * assumption.
      * econstructor; eassumption.
Qed.

Lemma invert_tyeq_sum :
  forall Ss Ts,
  <{{ Sum {TyList Ss} }}> === <{{ Sum {TyList Ts} }}> ->
  Forall2 type_eq Ss Ts.
Proof.
  intros. apply tyeq_implies_confluence in H as [U [H1 H2] ].
  apply typar_preserves_type_form_sum in H1 as [U1 [HU H1'] ].
  apply typar_preserves_type_form_sum in H2 as [V1 [HV H2'] ].
  subst U. inversion HV. subst V1. clear HV.
  apply typar_preserves_type_form_list in H1' as [Us [HU1 H1''] ].
  apply typar_preserves_type_form_list in H2' as [Vs [HV1 H2''] ].
  subst U1. inversion HV1. subst Vs. clear HV1.
  eapply Forall2_typar_tyeq; eassumption.
Qed.

Lemma invert_typing_inj :
  forall Gamma i v T,
  <[ Gamma |-- inj i v \in T ]> ->
  forall Ts,
  T === <{{ Sum {TyList Ts} }}> ->
  <[[ Gamma |-- Sum {TyList Ts} \in * ]]> ->
  exists Ti, nth_error Ts i = Some Ti /\ <[ Gamma |-- v \in Ti ]>.
Proof.
  intros Gamma i v T H.
  remember <{ inj i v }> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros.
  - apply IHtyping.
    + assumption.
    + eapply clos_rst1n_trans; eassumption.
    + assumption.
  - inversion Heqt. subst.
    apply invert_tyeq_sum in H2. inversion H3. inversion H6. subst.
    destruct (Forall2_nth_error_l _ _ _ _ _ _ _ H2 H0) as [Ti' [HTi' HT] ].
    exists Ti'. split.
    + assumption.
    + eapply T_Conv.
      * eassumption.
      * assumption.
      * eapply Forall_nth_error in H10; eassumption.
Qed.

(* Preservation *)
Theorem preservation :
  forall Gamma t T,
  <[ Gamma |-- t \in T ]> ->
  wf Gamma ->
  forall t',
  t --> t' ->
  <[ Gamma |-- t' \in T ]>.
Proof.
  intros Gamma t T H HW. induction H using typing_ind2; intros.
  - inversion H0.
  - inversion H1.
  - inversion H1.
    + subst t1. unfold tm_tm_betared.
      eapply invert_typing_abs in H as [HT1 [HK Ht] ];
      [ | apply rst1n_refl | eapply regularity; eassumption ].
      rewrite <- (instId'_Ty T2).
      eapply subst_typing.
      * eassumption.
      * intros [|x] S Hx; simpl in Hx.
        { inversion Hx; subst. rewrite instId'_Ty. eapply T_Conv.
          - eassumption.
          - apply clos_rst1n_sym. assumption.
          - assumption. }
        { rewrite instId'_Ty. apply T_Var. assumption. }
      * intros X J HX. apply K_TVar. assumption.
    + eapply T_App.
      * apply IHtyping1; assumption.
      * assumption.
    + eapply T_App.
      * eassumption.
      * apply IHtyping2; assumption.
  - inversion H1.
  - inversion H2.
    + subst. unfold tm_ty_betared, ty_ty_betared.
      eapply invert_typing_tyabs in H as [HK Ht];
      [ | apply rst1n_refl | eapply regularity; eassumption ].
      subst K0. eapply subst_typing.
      * eassumption.
      * intros x U Hx. simpl in Hx. rewrite tm_lookup_tyshift in Hx.
        destruct (tm_lookup Gamma x) as [V|] eqn:EqG; try discriminate.
        inversion Hx. asolve. apply T_Var. assumption.
      * intros [|X] J HJ; simpl in HJ.
        { inversion HJ; subst. assumption. }
        { rewrite ty_lookup_tyshift in HJ. apply K_TVar. assumption. }
    + eapply T_TApp; try eassumption.
      apply IHtyping; assumption.
  - eapply T_Conv.
    + apply IHtyping; assumption.
    + assumption.
    + assumption.
  - inversion H0. subst.
    apply T_Tuple.
    eapply Forall2_replace.
    + eassumption.
    + intros t0 T0 [Ht _]. assumption.
    + intros T0 [_ IH]. apply IH; assumption.
  - inversion H1; subst.
    + eapply invert_typing_tuple in H;
      [ | apply rst1n_refl | eapply regularity; eassumption ].
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ H H6) as [Ti' [HTi' Ht] ].
      rewrite H0 in HTi'. inversion HTi'. subst. assumption.
    + eapply T_Proj.
      * apply IHtyping; assumption.
      * assumption.
  - inversion H2; subst.
    eapply T_Inj.
    + apply IHtyping; assumption.
    + assumption.
    + assumption.
  - inversion H2; subst.
    + eapply invert_typing_inj in H as [Ti [HTi Hv] ];
      [ | apply rst1n_refl | eapply regularity; eassumption ].
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ H0 H8) as [Ti' [HTi' [Ht _] ] ].
      rewrite HTi in HTi'. inversion HTi'. subst.
      eapply T_App.
      * eassumption.
      * assumption.
    + eapply T_Case.
      * apply IHtyping; assumption.
      * eapply Forall2_impl; try eassumption. simpl.
        intros t T [H' _]. assumption.
      * assumption.
    + eapply T_Case.
      * eassumption.
      * eapply Forall2_replace.
        { eassumption. }
        { intros t T [H' _]. assumption. }
        { intros Ti [_ H']. apply H'; assumption. }
      * assumption.
  - inversion H.
Qed.

(* Progress *)
Lemma typar_type_form :
  forall T T' f,
  T ==> T' ->
  ty_form_of_type T = Some f ->
  ty_form_of_type T' = Some f.
Proof.
  intros T T' f H. destruct H; simpl; intros; try discriminate; assumption.
Qed.

Lemma multi_typar_type_form :
  forall T T' f,
  T ==>* T' ->
  ty_form_of_type T = Some f ->
  ty_form_of_type T' = Some f.
Proof.
  intros T T' f H. induction H; intros.
  - assumption.
  - apply IHclos_refl_trans_1n. eapply typar_type_form; eassumption.
Qed.

Lemma tyeq_type_form :
  forall T U f1 f2,
  T === U ->
  ty_form_of_type T = Some f1 ->
  ty_form_of_type U = Some f2 ->
  f1 = f2.
Proof.
  intros T U f1 f2 H HT HU.
  apply tyeq_implies_confluence in H as [V [H1 H2] ].
  eapply multi_typar_type_form in H1; try eassumption.
  eapply multi_typar_type_form in H2; try eassumption.
  rewrite H1 in H2. inversion H2. reflexivity.
Qed.

Lemma typing_tyeq_canonical_forms_agree :
  forall Gamma t T f1,
  <[ Gamma |-- t \in T ]> ->
  ty_form_of_term t = Some f1 ->
  forall U f2,
  T === U ->
  ty_form_of_type U = Some f2 ->
  f1 = f2.
Proof.
  intros Gamma t T f1 H.
  induction H; simpl; intros Ht U f2 HU Hf2; try discriminate;
  try (inversion Ht; eapply tyeq_type_form; try eassumption; reflexivity).
  eapply IHtyping.
  - assumption.
  - eapply clos_rst1n_trans; eassumption.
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
  induction H using typing_ind2; intros.
  - rewrite HG in H. discriminate H.
  - left. apply v_abs.
  - right. destruct (IHtyping1 HG) as [Hv1 | [t1' Hs1] ].
    + destruct (IHtyping2 HG) as [Hv2 | [t2' Hs2] ].
      * destruct Hv1;
        try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
        eexists. apply EV_LamApp. assumption.
      * eexists. apply EV_AppR; eassumption.
    + eexists. apply EV_AppL. eassumption.
  - left. apply v_tyabs.
  - right. destruct (IHtyping HG) as [Hv1 | [t1' Hs1] ].
    + destruct Hv1;
      try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
      eexists. apply EV_TypeLamApp.
    + eexists. apply EV_TypeApp. eassumption.
  - apply IHtyping. assumption.
  - destruct (list_progress ts) as [Hvs | [vs [t [t' [ts' [Heq [Hvs Hs] ] ] ] ] ] ].
    { eapply Forall2_Forall_l; try eassumption.
      intros t T [_ IH]. apply IH. assumption. }
    + left. apply v_tuple. assumption.
    + right. subst ts. eexists. apply EV_ProdIntro; eassumption.
  - right. destruct (IHtyping HG) as [Hv1 | [t1' Hs1] ].
    + destruct Hv1;
      try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
      eapply invert_typing_tuple in H.
      * destruct (Forall2_nth_error_r _ _ _ _ _ _ _ H H0) as [v [Hv _] ].
        eexists. eapply EV_ProdElimIntro; eassumption.
      * apply rst1n_refl.
      * eapply regularity.
        { eassumption. }
        { intros x U HU. rewrite HG in HU. discriminate HU. }
    + eexists. apply EV_ProdElim. eassumption.
  - destruct (IHtyping HG) as [Hv1 | [t1' Hs1] ].
    + left. apply v_inj. assumption.
    + right. eexists. apply EV_SumIntro. eassumption.
  - right. destruct (IHtyping HG) as [Hv1 | [t1' Hs1] ].
    + destruct Hv1;
      try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
      remember H as H'. clear HeqH'.
      apply invert_typing_inj with (Ts:=Ts) in H as [Ti [HTi Hv] ].
      * destruct (list_progress ts) as [Hvs | [vs [t [t' [ts' [Heq [Hvs Hs] ] ] ] ] ] ].
        { eapply Forall2_Forall_l; try eassumption.
          intros t T [_ IH]. apply IH. assumption. }
        { destruct (Forall2_nth_error_r _ _ _ _ _ _ _ H0 HTi) as [t [H _] ].
          eexists. apply EV_SumElimIntro; try eassumption. }
        { eexists. subst ts. apply EV_SumElimR; try eassumption.
          constructor. assumption.  }  
      * apply rst1n_refl.
      * eapply regularity.
        { eassumption. }
        { intros x U HU. rewrite HG in HU. discriminate HU. }
    + eexists. apply EV_SumElimL. eassumption.
  - left. apply v_unit.
Qed.
