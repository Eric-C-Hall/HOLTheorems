### Rubric
- ✅: Validated
- ⚠️: Confident, but more equivalency theorems could be good
- ❌: Slated/TODO
- ⚪: Voided/Bypassed

---

## Theorem 3s

### `theorem_3_polar_coding` ⚠️

```
∀(W : (bool, β) memoryless_channel) (R : real).
  wf_bdmc W ∧ 0 ≤ R ∧ Normal R < symmetric_capacity W ⇒
  ∃(C : real).
    0 < C ∧
    ∀n A.
      is_polar_info_set W (2 ** n) (flr (&(2 ** n) * R)) A ⇒
      real (block_error_prob_avg W (2 ** n) A) ≤
      C * inv (sqrt (sqrt (&(2 ** n))))
```

Definitions
- [`wf_bdmc_def`](#wf-bdmc)
- [`symmetric_capacity_def`](#sym-cap)
- [`is_polar_info_set_def`](#is-polar-info-set)
- [`block_error_prob_avg_def`](#block-err-prob-avg)

**NOTE**: `A` is for-all-ed into being, not actually produced,
and certainly not found in a computable manner.
(Really should say that the info set can be found,
and readily enough at that.)

⚠️: This has effectively been validated up to the channel definitions.

#### What This Should Be

I'd like to see `A` be obtained, not a thing taken for granted via universal quantification. And I'd like to see the final result be in terms of extreals.

```
∀(W : (bool, β) memoryless_channel) (R : real).
  wf_bdmc W ∧ 0 ≤ R ∧ Normal R < symmetric_capacity W ⇒
  ∃(C : real).
    0 < C ∧
    ∀n.
      let A = get_polar_info_set W (2 ** n) (flr (&(2 ** n) * R)) in
      (block_error_prob_avg W (2 ** n) A) ≤
      Normal C * inv (sqrt (sqrt (&(2 ** n))))
```

You could try to let the robot define `get_polar_info_set` as the process
that gets a polar info set. What probably matters (especially to piggyback of this older version is some theorem of the form).

```
∀W N K. ... ⇒
  is_polar_info_set W N K (get_polar_info_set W N K)
```

---

## Definitions

### `wf_bdmc_def` ✅
<a id="wf-bdmc"></a>

```
∀W. wf_bdmc W ⇔
    mcdomain W = 𝕌(:bool) ∧ FINITE (mccodomain W) ∧
    mcevents W = POW (mccodomain W)
```

**Translation**: Given $(X, (Y,\Tau), (\lambda x. \mu_x))$,
- $X = \mathbb{B}$
- $Y$ is FINITE
- $\Tau = 2^Y$
- $\forall x\in X: (Y,\Tau,\mu_x)$ is a probability space
- (Note that $W(y | x)$ in the paper is $\mu_x(\{y\})$)

---

### `symmetric_capacity_def` ⚠️
<a id="sym-cap"></a>

```
∀W. symmetric_capacity W =
    mutual_information_discrete 2 (mcdomain W) (mccodomain W)
      (λ(x,y).
         uniform_distribution (mcdomain W,POW (mcdomain W)) {x} *
         mcchannel W x {y})
```

**Definitions**:
- [`mutual_information_discrete`](#mut-info)
- [`uniform_distribution`](#uniform-dist)

Now, notably, there is the theorem `symmetric_capacity_bdmc_sum`:
```
∀W. wf_bdmc W ⇒
    symmetric_capacity W =
    ∑
      (λy.
         ∑
           (λx.
              1 / 2 * mcchannel W x {y} *
              logr 2
                (mcchannel W x {y} /
                 (1 / 2 * mcchannel W F {y} + 1 / 2 * mcchannel W T {y})))
           𝕌(:bool)) (mccodomain W)
```

Which exactly mirror's the paper's
$$
\sum_{y\in Y}\sum_{x\in X}\frac{1}{2}W(y|x)\log
  \frac{W(y|x)}{\frac{1}{2}W(y|0)+\frac{1}{2}W(y|1)}
$$

⚠️: Only validated in the B-DMC case.

---

### `mutual_information_discrete_def` ⚪
<a id="mut-info"></a>

Official Definition

```
∀b A B P.
  mutual_information_discrete b A B P =
  entropy_discrete b A (λx. ∑ (λy. P (x,y)) B) −
  conditional_entropy_discrete b A B P
```

Alternate via theorem
```
∀b A B P.
  FINITE A ∧ FINITE B ∧ (∀x y. x ∈ A ∧ y ∈ B ⇒ 0 ≤ P (x,y) ∧ P (x,y) ≠ +∞) ⇒
  mutual_information_discrete b A B P =
  (let
     PX x = ∑ (λy. P (x,y)) B;
     PY y = ∑ (λx. P (x,y)) A
   in
     ∑ (λ(x,y). P (x,y) * logr b (P (x,y) / (PX x * PY y))) (A × B))
```
---

### `uniform_distribution_def` ✅
<a id="uniform-dist"></a>

```
∀s. uniform_distribution s = (λa. &CARD a / &CARD (space s))
```

This is the measure for finite, uniform measure spaces.
If the whole space has $N$ elements, then for set $s$ with $n$ elements,
this evaluates to $\frac{n}{N}$.

---

### `is_polar_info_set_def` ⚠️
<a id="is-polar-info-set"></a>

```
∀W N K A.
  is_polar_info_set W N K A ⇔
  A ⊆ count N ∧ CARD A = K ∧
  ∀i j.
    i ∈ A ∧ j ∈ count N DIFF A ⇒
    bhattacharyya (split_channel W N i) ≤
    bhattacharyya (split_channel W N j)
```

This predicate is saying that given $(X,(Y,\Tau),(\lambda x.\mu_x))$ (in the paper $X$, $Y$, and $W$),
$N$, and $K$; then $A$ is the associated information set.
This definition is analogous to the specification on page 5: $A$ is a $K$-element subset of $\{1,...,N\}$, where
$$
\forall i\in A, j\in A^C: Z(W^{(i)}_N) \le Z(W^{(j)}_N)\text{.}
$$

⚠️: I trust this iff `splitchannel W N i` produces the correct analogue of $W^{(i)}_N$.

**Definitions**:
- [`bhattacharyya`](#bhattacharyya)
- [`split_channel`](#split-channel)

---

### `bhattacharyya` ✅
<a id="bhattacharyya"></a>

```
∀W. bhattacharyya W =
    ∑ (λx. sqrt (mcchannel W F {x} * mcchannel W T {x})) (mccodomain W)
```

(This is playing a little loose with paper representation vs code representation. Should maybe have symbol for code Bhattacharyya.)

$$
\begin{align*}
Z'((X,(Y,\Tau),(\lambda x.\mu_x)))
% Z(W)
  &= \sum_{y\in Y} \sqrt{\mu_{F}(\{x\})\mu_{T}(\{x\})}\\
  &= \sum_{y\in Y} \sqrt{W(x | F)W(x | T)}\\
  &= Z(W)
\end{align*}
$$

Matches paper pretty exactly, except using $F$ and $T$
instead of $0$ and $1$. Perhaps `x` in the definition should be `y` though, for clarity and consistency.

---


### `block_error_prob_avg_def` ⚠️
<a id="block-err-prob-avg"></a>

```
∀W N A.
  block_error_prob_avg W N A =
  1 / 2 pow CARD (count N DIFF A) *
  ∑ (λu_frozen. block_error_prob_fixed W N A u_frozen)
    (frozen_configs N A)
```

This gives the probability of block error averaged across all $u_{A^C}$.
This in analogous to the equation before (13) in the paper:
$$
P_e(N,K,A) \triangleq
  \sum_{u_{A^C}\in \mathcal{X}^{N-K}}
  \frac{1}{2^{N-K}}P_e(N,K,A,u_{A^C})
  \text{.}
$$

It drops the need for $K$ since $K=|A|$ (`CARD A`).
It also has the equivalent of $1/2^{|A^C|}$ outside the sum.
`frozen_configs N A` will give the equivalent of all $u_1^N$
with values zeroed on $A$,
as a means of getting all $u_{A^C}$ to sum over.

⚠️: So all this needs is for `block_error_prob_fixed W N A u_frozen`
to properly capture $P_e(N,K,A,u_{A^C})$.

**Definitions**:
- [`block_error_prob_fixed`](#block-err-prob-fixed)
- [`frozen_configs`](#frozen-configs)

---

<!-- <a id="frozen-configs"></a> -->

### `frozen_configs` ✅
<a id="frozen-configs"></a>

```
∀N A.
  frozen_configs N A =
  {u_f | LENGTH u_f = N ∧ ∀i. i < N ∧ i ∈ A ⇒ (u_f❲i❳ ⇔ F)}
```

This is all lists (spiritually vectors) of length $N$ where
indices in `A` are zeroed (`F`).
Notably, since $A$ in the paper is the information set, the `A` here is spiritually $A^C$.
It should perhaps be renamed `Ac` or some-such.

This gives all possibilities of $u_1^N$ from free variable $u_A$ described after equation 9 in the paper,
with the caveat that again $A$ is analogous to `count N DIFF A`.

Is probably actually intended to give all values of $u_{A^C}$ described before equation 13 (as part of [`block_error_prob_avg`](#block-err-prob-avg)).

Moreover, note the relationship with
[`coset_source_vectors`](#coset-source-vecs)
proven in `frozen_configs_alt_coset`:
```
∀N A.
  frozen_configs N A =
  coset_source_vectors N (count N DIFF A) (REPLICATE N F)
```

---

### `block_error_prob_fixed_def` ⚠️
<a id="block-err-prob-fixed"></a>

```
∀W N A u_frozen.
  block_error_prob_fixed W N A u_frozen =
  1 / 2 pow CARD (A ∩ count N) *
  ∑
    (λu.
       ∑
         (λy.
            if sc_decode W N A u_frozen y ≠ u then
              mcchannel (combine_channel W N) u {y}
            else 0) (cross_list (REPLICATE N (mccodomain W))))
    (coset_source_vectors N A u_frozen)
```

This gives the probability of block error for a fixed $u_{A^C}$.
This in analogous to the equation two before (13) in the paper:
$$
P_e(N,K,A,u_{A^C}) \triangleq
  \sum_{u_A\in\mathcal{X}^K}\frac{1}{2^K}
    \sum_{y_1^N\in\mathcal{Y}^N:\hat{u}_1^N(y_1^N)\ne u_1^N}
      W_N(y_1^N|u_1^N)
  \text{.}
$$

`1 / 2 pow CARD (A ∩ count N)` is the $1/2^K$, pulled out.

`coset_source_vectors N A u_frozen` gives the full $u_1^N$ that match
`u_frozen` on $A^C$.

`cross_list (REPLICATE N (mccodomain W))` gives **all** $y_1^N$.
Instead of the set being pruned here
(for only those where $\hat{u}_1^N(y_1^N)\ne u_1^N$),
decoding failure is explicitly checked for in the sum with
`sc_decode W N A u_frozen y ≠ u`;
On failure $W_N(y_1^N|u_1^N)$ is added via `mcchannel (combine_channel W N) u {y}`,
On success (which isn't summed in the original/paper), 0 is added.

⚠️: I trust this iff `combine_channel W num_inputs` produces the correct analogue of $W_N$, assuming $N$ is a power of $2$.

**Definitions**:
- [`sc_decode_def`](#decode)
- [`combine_channel`](#combine-channel)
- [`coset_source_vectors`](#coset-source-vecs)

---

### `sc_decode_def` ✅
<a id="decode"></a>

```
∀W N A u_frozen y.
  sc_decode W N A u_frozen y =
  FOLDL
    (λu_hat_prev i.
       u_hat_prev ⧺
       [if i ∈ A then sc_bit_decision W N i y u_hat_prev
        else u_frozen❲i❳]) [] (GENLIST I N)
```

`GENLIST I N` will be `[0; ...; N-1]`.
The accumulator is the list of prior bits `u_hat_prev` (analogous to $u_1^{i-1}$).
At each step, if the index is in $A$ then the most likely bit is chosen,
otherwise the frozen bit.

**Definition**:
- [`sc_bit_decision_def`](#decode-bit)

---

### `sc_bit_decision_def` ✅
<a id="decode-bit"></a>

```
∀W N i y u_hat_prev.
  sc_bit_decision W N i y u_hat_prev ⇔
  ¬(mcchannel (split_channel W N i) T {(y,u_hat_prev)} ≤
   mcchannel (split_channel W N i) F {(y,u_hat_prev)})
```

`u_hat_prev` is $u_1^{i-1}$ in the paper.

If $W^{(i)}_N(y_1^N,u_1^{i-1}|1) \gt W^{(i)}_N(y_1^N,u_1^{i-1}|0)$,
then `sc_bit_decision` evaluates to true, meaning $1$
(the more likely bit) is chosen.

If $W^{(i)}_N(y_1^N,u_1^{i-1}|1) \le W^{(i)}_N(y_1^N,u_1^{i-1}|0)$,
then `sc_bit_decision` evaluates to false, meaning $0$
(the equally or more likely bit) is chosen.

**NOTE:** This is mathematically correct, but it not practically how this would be chosen. The smart computation algorithm needs to be defined and shown equal to this.

---

### `coset_source_vectors` ✅
<a id="coset-source-vecs"></a>

```
∀N A u_frozen.
  coset_source_vectors N A u_frozen =
  {u | LENGTH u = N ∧ ∀i. i < N ∧ i ∉ A ⇒ (u❲i❳ ⇔ u_frozen❲i❳)}
```

This is all $u_1^N$ that contain $u_{A^C}$ (named `u_frozen` here),
that is to say match it on $A^C$.

---

### `split_channel` and `split_channel0` ⚠️
<a id="split-channel"></a>

```
∀W num_inputs i.
  split_channel W num_inputs i =
  memoryless_channel_ABS (split_channel0 W num_inputs i)
```

```
∀W num_inputs i.
  split_channel0 W num_inputs i =
  (𝕌(:bool),
   sigma_list (REPLICATE num_inputs (mccodomain W,mcevents W)) ×
   sigma_list (REPLICATE i (mcdomain W,POW (mcdomain W))),
   (λcurrent_chosen_value.
      ∑
        (λ(output,prior_chosen_values).
           ∑
             (λlater_chosen_values.
                1 / 2 pow (num_inputs − 1) *
                mcchannel (combine_channel W num_inputs)
                  (prior_chosen_values ⧺ [current_chosen_value] ⧺
                   later_chosen_values) {output})
             (cross_list (REPLICATE (num_inputs − i − 1) (mcdomain W))))))
```

The currying threw be for a while.
The `λcurrent_chosen_value.` takes in $u_i$.
The `∑ (λ(output,prior_chosen_values). _)` then takes in the set and applies the sum from equation 5 in the paper element-wise.
(It should be noted that `i` here is spiritually $i-1$ in the paper, not factoring in the different indexing.)

⚠️: I trust this iff `combine_channel W num_inputs` produces the correct analogue of $W_N$, assuming $N$ is a power of $2$.

---

### `combine_channel` and `combine_channel0` ⚠️
<a id="combine-channel"></a>

- `combine_channelTheory.combine_channel_alt`
  - `polar_encode_channel_def`
    - `transform_input_channel`
    - `polar_encode`
    - `repeat_channel`
- `combine_channelTheory.combine_channel_eq_recursive_combine`
  - `combine_channelTheory.recursive_combine_channel_def`

⚠️: Eric wrote these, so certainly human-validated.
