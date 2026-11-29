import OMAReductions.R_oeis_a069837_R1

/-! Every digit count `1 ≤ n ≤ 100` has an `n`-digit prime with all decimal digits in
`{2, 3, 5, 7}`. Small witnesses are checked by `norm_num`; larger ones carry a Lucas (Pratt)
certificate: a full factorization of `p - 1` into certified primes and a primitive root,
with modular powers evaluated by `reduce_mod_char`. -/

lemma OMA.A069837.mem_of_dvd_prod :
    ∀ (L : List ℕ), (∀ r ∈ L, r.Prime) → ∀ q, q.Prime → q ∣ L.prod → q ∈ L
  | [], _, q, hq, h => by simp at h; exact absurd h hq.ne_one
  | r :: L, hL, q, hq, h => by
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).1 h with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hq (hL r List.mem_cons_self)).1 h1
      simp [this]
    · exact List.mem_cons_of_mem _
        (OMA.A069837.mem_of_dvd_prod L (fun x hx => hL x (List.mem_cons_of_mem _ hx)) q hq h1)

/-- Lucas' primality test with the prime factors of `p - 1` listed explicitly. -/
lemma OMA.A069837.prime_of_cert (p a : ℕ) (L : List ℕ) (hL : ∀ r ∈ L, r.Prime)
    (hprod : L.prod = p - 1) (ha : (a : ZMod p) ^ (p - 1) = 1)
    (hd : ∀ q ∈ L, (a : ZMod p) ^ ((p - 1) / q) ≠ 1) : p.Prime :=
  lucas_primality p a ha fun q hq hdvd =>
    hd q (OMA.A069837.mem_of_dvd_prod L hL q hq (hprod ▸ hdvd))


lemma OMA.A069837.p_6376597 : Nat.Prime 6376597 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 2, 3, 531383] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_8777689 : Nat.Prime 8777689 := by
  refine OMA.A069837.prime_of_cert _ 13 [2, 2, 2, 3, 487, 751] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_24430949 : Nat.Prime 24430949 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 2179, 2803] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2931713881 : Nat.Prime 2931713881 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 2, 2, 3, 5, 24430949] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_24430949, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_11663893 : Nat.Prime 11663893 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 3, 3, 107999] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_11173073 : Nat.Prime 11173073 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 277, 2521] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_62644037 : Nat.Prime 62644037 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 7, 13, 113, 1523] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_104239677569 : Nat.Prime 104239677569 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 2, 13, 62644037] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_62644037, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_287701510090441 : Nat.Prime 287701510090441 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 2, 2, 3, 5, 23, 104239677569] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_104239677569, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3723931 : Nat.Prime 3723931 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 5, 7, 23, 257] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_37239311 : Nat.Prime 37239311 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 5, 3723931] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_3723931, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2308837283 : Nat.Prime 2308837283 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 31, 37239311] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_37239311, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_9609169 : Nat.Prime 9609169 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 2, 2, 2, 3, 200191] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1897751627363947 : Nat.Prime 1897751627363947 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 1171, 28109, 9609169] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_9609169, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_847811476415861 : Nat.Prime 847811476415861 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 11, 11, 17, 23, 2179, 411197] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1326087761 : Nat.Prime 1326087761 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 5, 2293, 7229] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_368652397559 : Nat.Prime 368652397559 := by
  refine OMA.A069837.prime_of_cert _ 19 [2, 139, 1326087761] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_1326087761, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_14008791107243 : Nat.Prime 14008791107243 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 19, 368652397559] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_368652397559, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4186183 : Nat.Prime 4186183 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 7, 11, 13, 17, 41] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_31835501 : Nat.Prime 31835501 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 5, 5, 63671] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4211381897 : Nat.Prime 4211381897 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 821, 641197] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_8640288751 : Nat.Prime 8640288751 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 5, 5, 5, 5, 41, 56197] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4131107 : Nat.Prime 4131107 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 7, 295079] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_57835499 : Nat.Prime 57835499 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 7, 4131107] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_4131107, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_31849079 : Nat.Prime 31849079 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 53, 300463] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4086045741227 : Nat.Prime 4086045741227 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 23, 2789, 31849079] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_31849079, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7669421 : Nat.Prime 7669421 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 5, 11, 71, 491] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_48547434931 : Nat.Prime 48547434931 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 5, 211, 7669421] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_7669421, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_45149114485831 : Nat.Prime 45149114485831 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 5, 31, 48547434931] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_48547434931, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1105701813758001191 : Nat.Prime 1105701813758001191 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 5, 31, 79, 45149114485831] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_45149114485831, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_11643040098871752541231 : Nat.Prime 11643040098871752541231 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 3, 3, 3, 3, 5, 13, 1105701813758001191] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1105701813758001191, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_91336386413 : Nat.Prime 91336386413 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 52189, 437527] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1498609104430128969331 : Nat.Prime 1498609104430128969331 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 3, 3, 5, 13, 193, 72661, 91336386413] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_91336386413, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4019269618081605895745743 : Nat.Prime 4019269618081605895745743 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 149, 1498609104430128969331] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1498609104430128969331, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_864479459 : Nat.Prime 864479459 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 307, 1061, 1327] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_20747507017 : Nat.Prime 20747507017 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 3, 864479459] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_864479459, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_805856339 : Nat.Prime 805856339 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 7, 17, 59, 57389] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_62856794443 : Nat.Prime 62856794443 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 13, 805856339] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_805856339, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_154250573563123 : Nat.Prime 154250573563123 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 409, 62856794443] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_62856794443, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_15560329247805363472327 : Nat.Prime 15560329247805363472327 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3121, 5387, 154250573563123] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_154250573563123, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_489717368947 : Nat.Prime 489717368947 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 3, 13, 43, 541, 89963] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_8814912641047 : Nat.Prime 8814912641047 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 489717368947] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_489717368947, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3758891 : Nat.Prime 3758891 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 5, 23, 59, 277] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_27507368875669 : Nat.Prime 27507368875669 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 11, 55439, 3758891] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_3758891, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1112057 : Nat.Prime 1112057 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 11, 12637] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_15568799 : Nat.Prime 15568799 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 7, 1112057] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_1112057, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_10026306557 : Nat.Prime 10026306557 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 7, 23, 15568799] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_15568799, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_140368291799 : Nat.Prime 140368291799 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 7, 10026306557] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_10026306557, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_15485793845033 : Nat.Prime 15485793845033 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 7, 29, 181, 2591, 20333] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_12113993 : Nat.Prime 12113993 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 11, 137659] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_41528377831 : Nat.Prime 41528377831 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 3, 5, 37, 71, 526943] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_6720011 : Nat.Prime 6720011 := by
  refine OMA.A069837.prime_of_cert _ 10 [2, 5, 11, 61091] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_685441123 : Nat.Prime 685441123 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 17, 6720011] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_6720011, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_10923511 : Nat.Prime 10923511 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 5, 13, 37, 757] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_240317243 : Nat.Prime 240317243 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 11, 10923511] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_10923511, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_182569823 : Nat.Prime 182569823 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 19, 101, 47569] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_115384128137 : Nat.Prime 115384128137 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 79, 182569823] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_182569823, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_94000616947866299726491 : Nat.Prime 94000616947866299726491 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 5, 113, 240317243, 115384128137] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_240317243, OMA.A069837.p_115384128137, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2216087 : Nat.Prime 2216087 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 17, 65179] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_22063362173 : Nat.Prime 22063362173 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 19, 131, 2216087] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2216087, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_14827829 : Nat.Prime 14827829 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 19, 195103] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_827215102185949 : Nat.Prime 827215102185949 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 3, 7, 53, 4177, 14827829] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_14827829, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_219682223221890657405303053064803 : Nat.Prime 219682223221890657405303053064803 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 7, 569, 1511, 22063362173, 827215102185949] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_22063362173, OMA.A069837.p_827215102185949, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1166482741 : Nat.Prime 1166482741 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 5, 3491, 5569] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1504762735891 : Nat.Prime 1504762735891 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 5, 43, 1166482741] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1166482741, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_39324367 : Nat.Prime 39324367 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 3, 3, 17, 109, 131] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1844312812301 : Nat.Prime 1844312812301 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 5, 7, 67, 39324367] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_39324367, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_505813854650423057 : Nat.Prime 505813854650423057 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 61, 281, 1844312812301] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1844312812301, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_59194661611 : Nat.Prime 59194661611 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 5, 7, 109, 401, 6449] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1302282555443 : Nat.Prime 1302282555443 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 11, 59194661611] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_59194661611, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2207299 : Nat.Prime 2207299 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 367883] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_22205427941 : Nat.Prime 22205427941 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 503, 2207299] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2207299, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_9340713263381651 : Nat.Prime 9340713263381651 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 5, 5, 47, 179, 22205427941] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_22205427941, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_52551797 : Nat.Prime 52551797 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 11, 19, 62861] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2013756499 : Nat.Prime 2013756499 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 3, 3, 13, 227, 12637] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_69445709 : Nat.Prime 69445709 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 839, 20693] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2708389734462319 : Nat.Prime 2708389734462319 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 3, 41, 158537, 69445709] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_69445709, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_45001016885955397 : Nat.Prime 45001016885955397 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 7, 83, 3331, 3967, 488459] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_6430701689 : Nat.Prime 6430701689 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 5939, 135349] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1929210506701 : Nat.Prime 1929210506701 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 5, 5, 6430701689] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_6430701689, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_309402922643692979 : Nat.Prime 309402922643692979 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 17, 53, 89, 1929210506701] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1929210506701, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_25248191 : Nat.Prime 25248191 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 5, 11, 229529] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2901219131429 : Nat.Prime 2901219131429 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 23, 1249, 25248191] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_25248191, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_34814629577149 : Nat.Prime 34814629577149 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 2901219131429] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_2901219131429, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1751438833 : Nat.Prime 1751438833 := by
  refine OMA.A069837.prime_of_cert _ 17 [2, 2, 2, 2, 3, 11, 13, 47, 61, 89] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7264835169932693 : Nat.Prime 7264835169932693 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 11, 31, 3041, 1751438833] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1751438833, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1226663 : Nat.Prime 1226663 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 97, 6323] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_23931097 : Nat.Prime 23931097 := by
  refine OMA.A069837.prime_of_cert _ 10 [2, 2, 2, 3, 7, 181, 787] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2835260648173 : Nat.Prime 2835260648173 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 3, 3, 1097, 23931097] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_23931097, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_21214981 : Nat.Prime 21214981 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 3, 3, 5, 17, 2311] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1097513381604103 : Nat.Prime 1097513381604103 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 127, 67891, 21214981] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_21214981, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1714381237 : Nat.Prime 1714381237 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 3, 37, 479, 2687] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3147603951133 : Nat.Prime 3147603951133 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 3, 3, 17, 1714381237] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1714381237, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_430489507187 : Nat.Prime 430489507187 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 1361, 4229, 37397] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_22228559889892654729 : Nat.Prime 22228559889892654729 := by
  refine OMA.A069837.prime_of_cert _ 19 [2, 2, 2, 3, 29, 74189, 430489507187] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_430489507187, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1694027 : Nat.Prime 1694027 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 31, 89, 307] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_508208101 : Nat.Prime 508208101 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 5, 5, 1694027] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1694027, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_248430415260437 : Nat.Prime 248430415260437 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 122209, 508208101] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_508208101, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2253023 : Nat.Prime 2253023 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 103, 10937] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_562881439 : Nat.Prime 562881439 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 7, 23, 43, 4517] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_185750874871 : Nat.Prime 185750874871 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 3, 5, 11, 562881439] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_562881439, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_58905688818617186334883 : Nat.Prime 58905688818617186334883 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 23459, 2253023, 185750874871] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_2253023, OMA.A069837.p_185750874871, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_109093335692079029092203317 : Nat.Prime 109093335692079029092203317 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 463, 58905688818617186334883] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_58905688818617186334883, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_654560014152474174553219903 : Nat.Prime 654560014152474174553219903 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 109093335692079029092203317] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_109093335692079029092203317, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_249888324353 : Nat.Prime 249888324353 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 37, 59, 149, 3001] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_8435941 : Nat.Prime 8435941 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 5, 23, 6113] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_29103996451 : Nat.Prime 29103996451 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 5, 5, 23, 8435941] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_8435941, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_35003555970503370860539 : Nat.Prime 35003555970503370860539 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 3, 41, 2609, 208213, 29103996451] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_29103996451, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_209373936449 : Nat.Prime 209373936449 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 29, 223, 505871] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_126043109742299 : Nat.Prime 126043109742299 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 7, 43, 209373936449] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_209373936449, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_252086219484599 : Nat.Prime 252086219484599 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 126043109742299] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, OMA.A069837.p_126043109742299, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_30464267 : Nat.Prime 30464267 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 7, 257, 8467] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3743692843097 : Nat.Prime 3743692843097 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 15361, 30464267] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_30464267, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_102270201087723847 : Nat.Prime 102270201087723847 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 29, 157, 3743692843097] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_3743692843097, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_46302511411208716233560789232105989 : Nat.Prime 46302511411208716233560789232105989 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 449, 252086219484599, 102270201087723847] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_252086219484599, OMA.A069837.p_102270201087723847, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_12616027 : Nat.Prime 12616027 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 311, 6761] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_6990575683719169 : Nat.Prime 6990575683719169 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 15031, 12616027] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_12616027, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_27962302734876677 : Nat.Prime 27962302734876677 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 6990575683719169] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_6990575683719169, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_9666707 : Nat.Prime 9666707 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 7, 19, 36341] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_82478051 : Nat.Prime 82478051 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 5, 5, 17, 19, 5107] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_84787436429 : Nat.Prime 84787436429 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 257, 82478051] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_82478051, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_105627102847534466154823 : Nat.Prime 105627102847534466154823 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 47, 457, 9666707, 84787436429] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_9666707, OMA.A069837.p_84787436429, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_120192001 : Nat.Prime 120192001 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 5, 313] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1355499851 : Nat.Prime 1355499851 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 5, 5, 163, 166319] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5611849 : Nat.Prime 5611849 := by
  refine OMA.A069837.prime_of_cert _ 14 [2, 2, 2, 3, 11, 29, 733] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_151079493866783 : Nat.Prime 151079493866783 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 13, 19, 54497, 5611849] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_5611849, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1071099827215674895253 : Nat.Prime 1071099827215674895253 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 37, 47903, 151079493866783] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_151079493866783, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_664944531781651694213332206323700971 : Nat.Prime 664944531781651694213332206323700971 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 5, 13, 13, 271, 1355499851, 1071099827215674895253] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1355499851, OMA.A069837.p_1071099827215674895253, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1039733 : Nat.Prime 1039733 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 259933] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4082719 : Nat.Prime 4082719 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 3, 680453] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_33959501392217 : Nat.Prime 33959501392217 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 1039733, 4082719] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_1039733, OMA.A069837.p_4082719, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5239669 : Nat.Prime 5239669 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 7, 7, 7, 19, 67] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1069199 : Nat.Prime 1069199 := by
  refine OMA.A069837.prime_of_cert _ 29 [2, 13, 17, 41, 59] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1849663 : Nat.Prime 1849663 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 3, 3, 34253] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_244155517 : Nat.Prime 244155517 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 3, 11, 1849663] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1849663, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_11597444378867348159 : Nat.Prime 11597444378867348159 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 97, 229, 1069199, 244155517] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_1069199, OMA.A069837.p_244155517, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_791432000303090490520145892486133 : Nat.Prime 791432000303090490520145892486133 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 31, 157, 223, 5239669, 11597444378867348159] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_5239669, OMA.A069837.p_11597444378867348159, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3309491 : Nat.Prime 3309491 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 5, 173, 1913] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4258693 : Nat.Prime 4258693 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 3, 118297] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2774766229 : Nat.Prime 2774766229 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 13, 31, 439, 1307] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_23635458738623 : Nat.Prime 23635458738623 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 4259, 2774766229] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_2774766229, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_242380039738165940171513 : Nat.Prime 242380039738165940171513 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 7, 43, 4258693, 23635458738623] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_4258693, OMA.A069837.p_23635458738623, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_267329237314867723392258621483728113 : Nat.Prime 267329237314867723392258621483728113 := by
  refine OMA.A069837.prime_of_cert _ 10 [2, 2, 2, 2, 3, 53, 131, 3309491, 242380039738165940171513] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_3309491, OMA.A069837.p_242380039738165940171513, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1018613 : Nat.Prime 1018613 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 7, 7, 5197] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1274084195639 : Nat.Prime 1274084195639 := by
  refine OMA.A069837.prime_of_cert _ 13 [2, 53, 61, 1549, 127207] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_8007499 : Nat.Prime 8007499 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 3, 3, 3, 49429] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7609446224711 : Nat.Prime 7609446224711 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 5, 11, 53, 163, 8007499] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_8007499, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_40992197586846872991670242836081857823 : Nat.Prime 40992197586846872991670242836081857823 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 29, 59, 1213, 1018613, 1274084195639, 7609446224711] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1018613, OMA.A069837.p_1274084195639, OMA.A069837.p_7609446224711, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_134773259 : Nat.Prime 134773259 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 233, 289213] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1886825627 : Nat.Prime 1886825627 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 7, 134773259] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_134773259, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_265051859 : Nat.Prime 265051859 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 419, 316291] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_101779913857 : Nat.Prime 101779913857 := by
  refine OMA.A069837.prime_of_cert _ 10 [2, 2, 2, 2, 2, 2, 2, 3, 265051859] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_265051859, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_75991231609091471931504039444402340579 : Nat.Prime 75991231609091471931504039444402340579 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 11, 31, 491, 308317, 425857, 1886825627, 101779913857] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1886825627, OMA.A069837.p_101779913857, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1646563 : Nat.Prime 1646563 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 29, 9463] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_780470863 : Nat.Prime 780470863 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 79, 1646563] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_1646563, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1728889 : Nat.Prime 1728889 := by
  refine OMA.A069837.prime_of_cert _ 19 [2, 2, 2, 3, 7, 41, 251] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_17172019 : Nat.Prime 17172019 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 3, 954001] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_279239124428909562758579 : Nat.Prime 279239124428909562758579 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 23, 839, 243707, 1728889, 17172019] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1728889, OMA.A069837.p_17172019, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1114125210739784598429791251847690865241 : Nat.Prime 1114125210739784598429791251847690865241 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 2, 2, 3, 5, 13, 29, 113, 780470863, 279239124428909562758579] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_780470863, OMA.A069837.p_279239124428909562758579, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7068511 : Nat.Prime 7068511 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 3, 3, 5, 78539] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3770238779 : Nat.Prime 3770238779 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 587, 1373, 2339] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7790621 : Nat.Prime 7790621 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 389531] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_623249681 : Nat.Prime 623249681 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 5, 7790621] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_7790621, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1246499363 : Nat.Prime 1246499363 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 623249681] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, OMA.A069837.p_623249681, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_17450991083 : Nat.Prime 17450991083 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 7, 1246499363] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_1246499363, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_82121597 : Nat.Prime 82121597 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 47, 191, 2287] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_33117997638161 : Nat.Prime 33117997638161 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 5, 71, 71, 82121597] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_82121597, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_337956410213312278200447932650344351305149 : Nat.Prime 337956410213312278200447932650344351305149 := by
  refine OMA.A069837.prime_of_cert _ 19 [2, 2, 3, 7, 7, 37, 7129, 3770238779, 17450991083, 33117997638161] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_3770238779, OMA.A069837.p_17450991083, OMA.A069837.p_33117997638161, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_19601471792372112135625980093719972375698643 : Nat.Prime 19601471792372112135625980093719972375698643 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 29, 337956410213312278200447932650344351305149] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_337956410213312278200447932650344351305149, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_997371733 : Nat.Prime 997371733 := by
  refine OMA.A069837.prime_of_cert _ 13 [2, 2, 3, 7, 2347, 5059] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4548015102481 : Nat.Prime 4548015102481 := by
  refine OMA.A069837.prime_of_cert _ 26 [2, 2, 2, 2, 3, 5, 19, 997371733] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_997371733, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_179967197 : Nat.Prime 179967197 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 401, 112199] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1102716297778133131 : Nat.Prime 1102716297778133131 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 3, 5, 7639, 26737, 179967197] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_179967197, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_19848893360006396359 : Nat.Prime 19848893360006396359 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 3, 3, 1102716297778133131] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_1102716297778133131, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_6865193315771488326916953151 : Nat.Prime 6865193315771488326916953151 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 3, 5, 5, 23, 29, 3457, 19848893360006396359] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_19848893360006396359, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_812484980984483651111636514053508136457493883 : Nat.Prime 812484980984483651111636514053508136457493883 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 4337, 4548015102481, 6865193315771488326916953151] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_4548015102481, OMA.A069837.p_6865193315771488326916953151, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5474173 : Nat.Prime 5474173 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 11, 113, 367] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1237163099 : Nat.Prime 1237163099 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 113, 5474173] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_5474173, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_107477963 : Nat.Prime 107477963 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 163, 329687] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_644867779 : Nat.Prime 644867779 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 107477963] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_107477963, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_34141635931355539 : Nat.Prime 34141635931355539 := by
  refine OMA.A069837.prime_of_cert _ 10 [2, 3, 383, 23039, 644867779] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_644867779, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_105149745270837275610037591 : Nat.Prime 105149745270837275610037591 := by
  refine OMA.A069837.prime_of_cert _ 19 [2, 3, 3, 3, 5, 7, 11, 148139, 34141635931355539] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_34141635931355539, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_249210994977110051757774472850279 : Nat.Prime 249210994977110051757774472850279 := by
  refine OMA.A069837.prime_of_cert _ 23 [2, 23, 67, 769, 105149745270837275610037591] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_105149745270837275610037591, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_480751847 : Nat.Prime 480751847 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 239, 251, 4007] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_64788457 : Nat.Prime 64788457 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 3, 139, 19421] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_113120645923 : Nat.Prime 113120645923 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 3, 97, 64788457] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_64788457, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_66639824995822993 : Nat.Prime 66639824995822993 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 2, 3, 3, 4091, 113120645923] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_113120645923, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_167471531 : Nat.Prime 167471531 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 5, 149, 112397] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3697986720991333436119879 : Nat.Prime 3697986720991333436119879 := by
  refine OMA.A069837.prime_of_cert _ 15 [2, 3, 53, 83, 173, 10667, 453347, 167471531] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_167471531, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_72711361 : Nat.Prime 72711361 := by
  refine OMA.A069837.prime_of_cert _ 13 [2, 2, 2, 2, 2, 2, 3, 3, 5, 25247] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_9258961 : Nat.Prime 9258961 := by
  refine OMA.A069837.prime_of_cert _ 14 [2, 2, 2, 2, 3, 5, 173, 223] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_476176655351687 : Nat.Prime 476176655351687 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 97, 151, 1163, 1237, 11299] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_10460708607445140432126713239 : Nat.Prime 10460708607445140432126713239 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 3, 3, 11, 23, 521, 9258961, 476176655351687] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_9258961, OMA.A069837.p_476176655351687, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_70755961042335136309253853054051787 : Nat.Prime 70755961042335136309253853054051787 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 7, 161047, 10460708607445140432126713239] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_10460708607445140432126713239, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_310015861 : Nat.Prime 310015861 := by
  refine OMA.A069837.prime_of_cert _ 10 [2, 2, 3, 5, 7, 11, 67103] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4768007689545246383 : Nat.Prime 4768007689545246383 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 653, 881, 13367, 310015861] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_310015861, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1999099 : Nat.Prime 1999099 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 3, 17, 47, 139] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_35933221 : Nat.Prime 35933221 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 3, 3, 3, 5, 41, 541] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2705300809456697258526515391569297 : Nat.Prime 2705300809456697258526515391569297 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 53, 547, 5869, 98041, 141101, 1999099, 35933221] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1999099, OMA.A069837.p_35933221, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7607939 : Nat.Prime 7607939 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 13, 53, 5521] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2598731 : Nat.Prime 2598731 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 5, 31, 83, 101] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_15592387 : Nat.Prime 15592387 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 2598731] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_2598731, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_178314537733 : Nat.Prime 178314537733 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 2, 3, 953, 15592387] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_15592387, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_126000618652892461 : Nat.Prime 126000618652892461 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 5, 11777, 178314537733] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_178314537733, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_19295273 : Nat.Prime 19295273 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 17, 337, 421] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_34907459 : Nat.Prime 34907459 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 1297, 13457] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_877360723389937 : Nat.Prime 877360723389937 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 2, 3, 3, 347, 503, 34907459] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_34907459, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2877915495138674377526171 : Nat.Prime 2877915495138674377526171 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 5, 17, 19295273, 877360723389937] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_19295273, OMA.A069837.p_877360723389937, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3640817 : Nat.Prime 3640817 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 313, 727] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1555881300049 : Nat.Prime 1555881300049 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 2, 2, 2, 3, 29, 307, 3640817] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_3640817, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_93352878002941 : Nat.Prime 93352878002941 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 5, 1555881300049] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1555881300049, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_30839362361 : Nat.Prime 30839362361 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 5, 37, 3307, 6301] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_498406310770036377349 : Nat.Prime 498406310770036377349 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 3, 131, 883, 3881, 30839362361] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_30839362361, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_64115120337740902621372619947925537603 : Nat.Prime 64115120337740902621372619947925537603 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 13, 53, 93352878002941, 498406310770036377349] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_93352878002941, OMA.A069837.p_498406310770036377349, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3072230251962387953714776107328446843091217819 : Nat.Prime 3072230251962387953714776107328446843091217819 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 53, 251, 1801, 64115120337740902621372619947925537603] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_64115120337740902621372619947925537603, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3739129 : Nat.Prime 3739129 := by
  refine OMA.A069837.prime_of_cert _ 41 [2, 2, 2, 3, 155797] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_974454408691 : Nat.Prime 974454408691 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 3, 5, 7, 17, 73, 3739129] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_3739129, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2084051 : Nat.Prime 2084051 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 5, 5, 41681] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_14834275019 : Nat.Prime 14834275019 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3559, 2084051] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_2084051, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_68995856177 : Nat.Prime 68995856177 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 13, 13, 1031, 24749] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1367400683616519890996969 : Nat.Prime 1367400683616519890996969 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 167, 14834275019, 68995856177] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_14834275019, OMA.A069837.p_68995856177, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1895996765882157985259667306331 : Nat.Prime 1895996765882157985259667306331 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 5, 46219, 1367400683616519890996969] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1367400683616519890996969, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4208747164006506806085190331909159035116358439 : Nat.Prime 4208747164006506806085190331909159035116358439 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 17, 67, 974454408691, 1895996765882157985259667306331] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_974454408691, OMA.A069837.p_1895996765882157985259667306331, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_765743887 : Nat.Prime 765743887 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 3, 3, 17, 1051, 2381] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3062975549 : Nat.Prime 3062975549 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 765743887] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_765743887, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_89138714426999 : Nat.Prime 89138714426999 := by
  refine OMA.A069837.prime_of_cert _ 37 [2, 14551, 3062975549] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_3062975549, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_26206782041537707 : Nat.Prime 26206782041537707 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 7, 7, 89138714426999] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_89138714426999, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4451593 : Nat.Prime 4451593 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 3, 185483] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_697457784869 : Nat.Prime 697457784869 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 13, 23, 131, 4451593] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_4451593, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_32048185214730551 : Nat.Prime 32048185214730551 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 5, 5, 919, 697457784869] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_697457784869, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_10482351741551 : Nat.Prime 10482351741551 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 5, 5, 13, 13, 10433, 118903] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1500855449273797364669 : Nat.Prime 1500855449273797364669 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 67, 107, 4993, 10482351741551] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_10482351741551, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2772529 : Nat.Prime 2772529 := by
  refine OMA.A069837.prime_of_cert _ 23 [2, 2, 2, 2, 3, 11, 59, 89] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_215321329 : Nat.Prime 215321329 := by
  refine OMA.A069837.prime_of_cert _ 13 [2, 2, 2, 2, 3, 3, 3, 3, 3, 55381] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7616148637 : Nat.Prime 7616148637 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 1657, 383029] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_91589183553430873 : Nat.Prime 91589183553430873 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 3, 3, 167023, 7616148637] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_7616148637, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4435987951 : Nat.Prime 4435987951 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 3, 5, 5, 19, 163, 1061] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_26569003825454323 : Nat.Prime 26569003825454323 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 3, 998237, 4435987951] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_4435987951, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_289713253271450170678787 : Nat.Prime 289713253271450170678787 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 1699, 3209, 26569003825454323] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_26569003825454323, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_702583147583823821382511785962891753739048379 : Nat.Prime 702583147583823821382511785962891753739048379 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 1471, 91589183553430873, 289713253271450170678787] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_91589183553430873, OMA.A069837.p_289713253271450170678787, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_58436941 : Nat.Prime 58436941 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 5, 883, 1103] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5580844739383 : Nat.Prime 5580844739383 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 3, 11, 1447, 58436941] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_58436941, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_368541307 : Nat.Prime 368541307 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 3, 3, 3, 7, 974977] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_88449913681 : Nat.Prime 88449913681 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 2, 2, 2, 3, 5, 368541307] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_368541307, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_48628789415863481639 : Nat.Prime 48628789415863481639 := by
  refine OMA.A069837.prime_of_cert _ 19 [2, 11, 1031, 24239, 88449913681] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_88449913681, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_9027301 : Nat.Prime 9027301 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 5, 5, 30091] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_11600891226971467 : Nat.Prime 11600891226971467 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 7, 467, 65519, 9027301] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_9027301, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2460219795947626700466541 : Nat.Prime 2460219795947626700466541 := by
  refine OMA.A069837.prime_of_cert _ 10 [2, 2, 3, 5, 31, 113, 1009, 11600891226971467] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_11600891226971467, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_26762270940318283247675032999 : Nat.Prime 26762270940318283247675032999 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 3, 7, 7, 37, 2460219795947626700466541] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2460219795947626700466541, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1136767 : Nat.Prime 1136767 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 41, 4621] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_137080458997 : Nat.Prime 137080458997 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 3, 13, 773, 1136767] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1136767, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_705763231 : Nat.Prime 705763231 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 5, 643, 36587] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_41435359292011 : Nat.Prime 41435359292011 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 5, 19, 103, 705763231] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_705763231, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_133491539141 : Nat.Prime 133491539141 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 59, 4091, 27653] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_495253610213111 : Nat.Prime 495253610213111 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 5, 7, 53, 133491539141] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_133491539141, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3315989 : Nat.Prime 3315989 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 13, 43, 1483] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_6631979 : Nat.Prime 6631979 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3315989] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, OMA.A069837.p_3315989, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_119375623 : Nat.Prime 119375623 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 3, 3, 6631979] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_6631979, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4775024921 : Nat.Prime 4775024921 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 5, 119375623] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_119375623, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_12025755419 : Nat.Prime 12025755419 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 41413, 145193] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_574232818195757968991 : Nat.Prime 574232818195757968991 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 5, 4775024921, 12025755419] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_4775024921, OMA.A069837.p_12025755419, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_74305361281517069551186092070420704589637042043978435320918483 : Nat.Prime 74305361281517069551186092070420704589637042043978435320918483 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 23, 137080458997, 41435359292011, 495253610213111, 574232818195757968991] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_137080458997, OMA.A069837.p_41435359292011, OMA.A069837.p_495253610213111, OMA.A069837.p_574232818195757968991, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1372718233 : Nat.Prime 1372718233 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 2, 2, 3, 3, 3, 19, 53, 6311] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_12755297821037 : Nat.Prime 12755297821037 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 23, 101, 1372718233] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1372718233, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_197400989078368613 : Nat.Prime 197400989078368613 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 53, 73, 12755297821037] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_12755297821037, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3948019781567372261 : Nat.Prime 3948019781567372261 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 197400989078368613] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_197400989078368613, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_16281130102381 : Nat.Prime 16281130102381 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 3, 5, 11, 13, 233, 1499, 1811] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_168636541 : Nat.Prime 168636541 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 5, 43, 163, 401] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_152091272689409 : Nat.Prime 152091272689409 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 13, 271, 168636541] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_168636541, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3253750186694168021779079037307 : Nat.Prime 3253750186694168021779079037307 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 3, 73, 16281130102381, 152091272689409] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_16281130102381, OMA.A069837.p_152091272689409, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2207483 : Nat.Prime 2207483 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 211, 5231] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_17289006857 : Nat.Prime 17289006857 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 11, 89, 2207483] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2207483, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3834252206704319 : Nat.Prime 3834252206704319 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 7, 7, 31, 73, 17289006857] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_17289006857, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_67702847 : Nat.Prime 67702847 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 23, 271, 5431] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3343479448389804946253 : Nat.Prime 3343479448389804946253 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 479, 52817, 488003, 67702847] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_67702847, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_15589463 : Nat.Prime 15589463 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 7, 19, 103, 569] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_31833683447 : Nat.Prime 31833683447 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 1021, 15589463] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_15589463, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_88857254501333809106347 : Nat.Prime 88857254501333809106347 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 3, 3, 3, 109, 8803, 17957, 31833683447] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_31833683447, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2854658113 : Nat.Prime 2854658113 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 2, 2, 2, 3, 1223, 12157] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1829797 : Nat.Prime 1829797 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 3, 139, 1097] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_71955516323 : Nat.Prime 71955516323 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 19, 10039, 188621] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2277045021097695576509 : Nat.Prime 2277045021097695576509 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 11, 283, 1279, 1987, 71955516323] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_71955516323, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_121610343821726484251826895793 : Nat.Prime 121610343821726484251826895793 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 7, 476849, 2277045021097695576509] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2277045021097695576509, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2122254291871580087868839534217093990262790941 : Nat.Prime 2122254291871580087868839534217093990262790941 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 3, 5, 307, 172589, 1829797, 121610343821726484251826895793] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1829797, OMA.A069837.p_121610343821726484251826895793, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_6864232015155189865683501802508974104669912596316047 : Nat.Prime 6864232015155189865683501802508974104669912596316047 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 7, 103, 2243, 2122254291871580087868839534217093990262790941] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2122254291871580087868839534217093990262790941, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_45819373 : Nat.Prime 45819373 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 191, 19991] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1748781961 : Nat.Prime 1748781961 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 2, 2, 3, 5, 97, 150239] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_104926917661 : Nat.Prime 104926917661 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 5, 1748781961] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1748781961, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_629561505967 : Nat.Prime 629561505967 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 104926917661] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_104926917661, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_200163059 : Nat.Prime 200163059 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 71, 139, 10141] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_498125388301283 : Nat.Prime 498125388301283 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 7, 149, 1193, 200163059] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_200163059, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_13573897 : Nat.Prime 13573897 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 3, 7, 43, 1879] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5918219093 : Nat.Prime 5918219093 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 109, 13573897] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_13573897, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_12724798381173859 : Nat.Prime 12724798381173859 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 7, 51193, 5918219093] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_5918219093, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_36359876240173 : Nat.Prime 36359876240173 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 3, 29, 947, 2659, 13831] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1870248117268204705567 : Nat.Prime 1870248117268204705567 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 3, 3, 19, 150401, 36359876240173] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_36359876240173, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_193620247 : Nat.Prime 193620247 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 2243, 14387] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5012243 : Nat.Prime 5012243 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 37, 67733] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_10548929 : Nat.Prime 10548929 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 13, 31, 409] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_16622415937498144661219 : Nat.Prime 16622415937498144661219 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 1571, 100057, 5012243, 10548929] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_5012243, OMA.A069837.p_10548929, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_40167682864071984516355603523617813122593 : Nat.Prime 40167682864071984516355603523617813122593 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 61, 467, 13691, 193620247, 16622415937498144661219] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_193620247, OMA.A069837.p_16622415937498144661219, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_150247066503113915100068562164694635118219903413124968881150463 : Nat.Prime 150247066503113915100068562164694635118219903413124968881150463 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 1870248117268204705567, 40167682864071984516355603523617813122593] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, OMA.A069837.p_1870248117268204705567, OMA.A069837.p_40167682864071984516355603523617813122593, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1014804227791 : Nat.Prime 1014804227791 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 3, 3, 3, 5, 229, 971, 16903] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1608133 : Nat.Prime 1608133 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 3, 17, 7883] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1100509 : Nat.Prime 1100509 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 293, 313] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_77035631 : Nat.Prime 77035631 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 5, 7, 1100509] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_1100509, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_247767080773847 : Nat.Prime 247767080773847 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 1608133, 77035631] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, OMA.A069837.p_1608133, OMA.A069837.p_77035631, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_120858474431943221 : Nat.Prime 120858474431943221 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 7, 157, 227, 283, 1283, 66713] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4457876251273210371811043827 : Nat.Prime 4457876251273210371811043827 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 3, 13, 2389, 65981, 120858474431943221] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_120858474431943221, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_38123284598067052708800673160756693778779525058341 : Nat.Prime 38123284598067052708800673160756693778779525058341 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 47, 73, 503, 247767080773847, 4457876251273210371811043827] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_247767080773847, OMA.A069837.p_4457876251273210371811043827, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_29247878812872857181957684008981862931568908940209233382787376637 : Nat.Prime 29247878812872857181957684008981862931568908940209233382787376637 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 3, 3, 7, 1014804227791, 38123284598067052708800673160756693778779525058341] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1014804227791, OMA.A069837.p_38123284598067052708800673160756693778779525058341, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_135988781782556737 : Nat.Prime 135988781782556737 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 2, 2, 2, 3, 3, 11, 13913, 22013, 70079] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_19582384576688170129 : Nat.Prime 19582384576688170129 := by
  refine OMA.A069837.prime_of_cert _ 19 [2, 2, 2, 2, 3, 3, 135988781782556737] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_135988781782556737, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_26579758057476153961195571 : Nat.Prime 26579758057476153961195571 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 5, 13, 53, 197, 19582384576688170129] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_19582384576688170129, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_6895289 : Nat.Prime 6895289 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 73, 11807] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_206858671 : Nat.Prime 206858671 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 5, 6895289] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_6895289, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7521694067 : Nat.Prime 7521694067 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 18973, 198221] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_887627771 : Nat.Prime 887627771 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 5, 5683, 15619] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_16011029733299 : Nat.Prime 16011029733299 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 29, 311, 887627771] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_887627771, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2154190782283977834879604761278501497 : Nat.Prime 2154190782283977834879604761278501497 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 3, 3, 1201, 206858671, 7521694067, 16011029733299] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_206858671, OMA.A069837.p_7521694067, OMA.A069837.p_16011029733299, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_128709029 : Nat.Prime 128709029 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 7, 409, 11239] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_257418059 : Nat.Prime 257418059 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 128709029] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, OMA.A069837.p_128709029, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_37454981717 : Nat.Prime 37454981717 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 19319, 484691] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_28071479833633770577 : Nat.Prime 28071479833633770577 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 2, 3, 7, 47, 47459, 37454981717] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_37454981717, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2161403099 : Nat.Prime 2161403099 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 25343, 42643] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_528623569 : Nat.Prime 528623569 := by
  refine OMA.A069837.prime_of_cert _ 13 [2, 2, 2, 2, 3, 3, 11, 17, 67, 293] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_12686965657 : Nat.Prime 12686965657 := by
  refine OMA.A069837.prime_of_cert _ 10 [2, 2, 2, 3, 528623569] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_528623569, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_29190333967 : Nat.Prime 29190333967 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 97, 3041, 16493] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_291903339671 : Nat.Prime 291903339671 := by
  refine OMA.A069837.prime_of_cert _ 19 [2, 5, 29190333967] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_29190333967, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_925333586757071 : Nat.Prime 925333586757071 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 5, 317, 291903339671] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_291903339671, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_257954937523966298076617921894432984180333 : Nat.Prime 257954937523966298076617921894432984180333 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 7, 67, 5419, 2161403099, 12686965657, 925333586757071] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2161403099, OMA.A069837.p_12686965657, OMA.A069837.p_925333586757071, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5944061 : Nat.Prime 5944061 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 439, 677] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_31697353 : Nat.Prime 31697353 := by
  refine OMA.A069837.prime_of_cert _ 10 [2, 2, 2, 3, 3, 3, 257, 571] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_697341767 : Nat.Prime 697341767 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 11, 31697353] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_31697353, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_82043051 : Nat.Prime 82043051 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 5, 5, 31, 41, 1291] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_741833267143 : Nat.Prime 741833267143 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 11, 137, 82043051] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_82043051, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2451186210877 : Nat.Prime 2451186210877 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 13, 29, 991, 546739] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3912680389537 : Nat.Prime 3912680389537 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 2, 2, 3, 3, 1051, 1733, 7459] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7788457214311 : Nat.Prime 7788457214311 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 3, 5, 37, 139, 499, 101161] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4141169431592444567 : Nat.Prime 4141169431592444567 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 7, 163, 233, 7788457214311] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_7788457214311, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_55683209 : Nat.Prime 55683209 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 7, 7, 142049] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_445465673 : Nat.Prime 445465673 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 55683209] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_55683209, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_296680138219 : Nat.Prime 296680138219 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 3, 37, 445465673] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_445465673, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_9100054061327 : Nat.Prime 9100054061327 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 19, 107, 269, 347, 23977] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_701780663 : Nat.Prime 701780663 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 11, 877, 36373] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5465741 : Nat.Prime 5465741 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 7, 39041] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3658262233 : Nat.Prime 3658262233 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 2, 2, 3, 17, 61, 146989] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_16028415284063247258753940484743 : Nat.Prime 16028415284063247258753940484743 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 11, 113, 643, 2347, 23741, 5465741, 3658262233] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_5465741, OMA.A069837.p_3658262233, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_22496863809778477990362545814490967849219 : Nat.Prime 22496863809778477990362545814490967849219 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 701780663, 16028415284063247258753940484743] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, OMA.A069837.p_701780663, OMA.A069837.p_16028415284063247258753940484743, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_47370751 : Nat.Prime 47370751 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 5, 5, 5, 7, 7, 1289] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_33840193 : Nat.Prime 33840193 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 2, 2, 2, 3, 337, 523] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_380093047777 : Nat.Prime 380093047777 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 2, 2, 3, 3, 3, 13, 33840193] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_33840193, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2995999 : Nat.Prime 2995999 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 347, 1439] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1037208078647861401 : Nat.Prime 1037208078647861401 := by
  refine OMA.A069837.prime_of_cert _ 13 [2, 2, 2, 3, 3, 5, 5, 7, 43, 638977, 2995999] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2995999, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_234409025774416676627 : Nat.Prime 234409025774416676627 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 113, 1037208078647861401] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_1037208078647861401, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_791675813 : Nat.Prime 791675813 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 19, 61, 170767] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_46732724351 : Nat.Prime 46732724351 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 5, 5, 13, 139, 517241] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_55495751316424233544501 : Nat.Prime 55495751316424233544501 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 5, 5, 5, 791675813, 46732724351] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_791675813, OMA.A069837.p_46732724351, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_105363919 : Nat.Prime 105363919 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 3, 3, 11, 532141] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_16577677 : Nat.Prime 16577677 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 3, 3, 29, 67, 79] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3155363 : Nat.Prime 3155363 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 7, 225383] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7635978461 : Nat.Prime 7635978461 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 11, 11, 3155363] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_3155363, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4054741 : Nat.Prime 4054741 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 5, 67579] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_409715359087 : Nat.Prime 409715359087 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 11, 1531, 4054741] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_4054741, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_624552909526168812995011766598439 : Nat.Prime 624552909526168812995011766598439 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 3, 223, 16577677, 7635978461, 409715359087] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_16577677, OMA.A069837.p_7635978461, OMA.A069837.p_409715359087, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2255885109208521752537982500953561669 : Nat.Prime 2255885109208521752537982500953561669 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 7, 43, 624552909526168812995011766598439] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_624552909526168812995011766598439, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_85373432037363538755441555403564079562446957159483009834388523 : Nat.Prime 85373432037363538755441555403564079562446957159483009834388523 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 241, 1741, 334099, 427043, 105363919, 2255885109208521752537982500953561669] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_105363919, OMA.A069837.p_2255885109208521752537982500953561669, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1004033 : Nat.Prime 1004033 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 37, 53] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_6512861 : Nat.Prime 6512861 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 325643] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2151013 : Nat.Prime 2151013 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 79, 2269] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_90342547 : Nat.Prime 90342547 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 7, 2151013] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_2151013, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_6561453361 : Nat.Prime 6561453361 := by
  refine OMA.A069837.prime_of_cert _ 31 [2, 2, 2, 2, 3, 5, 7, 11, 355057] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_154955477 : Nat.Prime 154955477 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 13, 17, 59, 2971] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_232247268927601 : Nat.Prime 232247268927601 := by
  refine OMA.A069837.prime_of_cert _ 23 [2, 2, 2, 2, 3, 5, 5, 1249, 154955477] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_154955477, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_355493445506909036783944251522163 : Nat.Prime 355493445506909036783944251522163 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 229, 169783, 6561453361, 232247268927601] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_6561453361, OMA.A069837.p_232247268927601, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_14157931778187638855162142515933294947834169 : Nat.Prime 14157931778187638855162142515933294947834169 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 44221, 112577, 355493445506909036783944251522163] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_355493445506909036783944251522163, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1330226161777458751615172534981058025597153799531980721 : Nat.Prime 1330226161777458751615172534981058025597153799531980721 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 5, 13, 90342547, 14157931778187638855162142515933294947834169] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_90342547, OMA.A069837.p_14157931778187638855162142515933294947834169, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5284001 : Nat.Prime 5284001 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 5, 5, 5, 1321] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_63408013 : Nat.Prime 63408013 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 5284001] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_5284001, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_9633459738803 : Nat.Prime 9633459738803 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 43, 823, 2459, 55351] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_282290330733146741 : Nat.Prime 282290330733146741 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 5, 47, 293, 313, 13711, 238829] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_12387619 : Nat.Prime 12387619 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 688201] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_49550477 : Nat.Prime 49550477 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 12387619] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_12387619, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_396403817 : Nat.Prime 396403817 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 49550477] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_49550477, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_15546491 : Nat.Prime 15546491 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 5, 53, 29333] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1585742083 : Nat.Prime 1585742083 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 17, 15546491] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_15546491, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_19028904997 : Nat.Prime 19028904997 := by
  refine OMA.A069837.prime_of_cert _ 14 [2, 2, 3, 1585742083] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_1585742083, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1099326067425543878925385857454681 : Nat.Prime 1099326067425543878925385857454681 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 2, 2, 3, 5, 13, 73, 8999, 142211, 396403817, 19028904997] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_396403817, OMA.A069837.p_19028904997, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_9101039 : Nat.Prime 9101039 := by
  refine OMA.A069837.prime_of_cert _ 19 [2, 19, 37, 6473] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_156767071366177 : Nat.Prime 156767071366177 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 2, 2, 3, 179429, 9101039] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_9101039, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_61645061 : Nat.Prime 61645061 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 17, 23, 7883] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_11542673 : Nat.Prime 11542673 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 131, 5507] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3140230360343 : Nat.Prime 3140230360343 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 136027, 11542673] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_11542673, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_6280460720687 : Nat.Prime 6280460720687 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3140230360343] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, OMA.A069837.p_3140230360343, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3458053 : Nat.Prime 3458053 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 3, 3, 3, 13, 821] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1009843 : Nat.Prime 1009843 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 47, 3581] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_90885871 : Nat.Prime 90885871 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 5, 1009843] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1009843, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1816051076069 : Nat.Prime 1816051076069 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 456899, 993683] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_9612461858389528507705463102869259 : Nat.Prime 9612461858389528507705463102869259 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 683, 12329, 3458053, 90885871, 1816051076069] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_3458053, OMA.A069837.p_90885871, OMA.A069837.p_1816051076069, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_19224923716779057015410926205738519 : Nat.Prime 19224923716779057015410926205738519 := by
  refine OMA.A069837.prime_of_cert _ 13 [2, 9612461858389528507705463102869259] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, OMA.A069837.p_9612461858389528507705463102869259, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_8752605677469203029522809601189352595352187098665104895479623 : Nat.Prime 8752605677469203029522809601189352595352187098665104895479623 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 37, 5297, 61645061, 6280460720687, 19224923716779057015410926205738519] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_61645061, OMA.A069837.p_6280460720687, OMA.A069837.p_19224923716779057015410926205738519, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_6674711 : Nat.Prime 6674711 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 5, 7, 17, 71, 79] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_89981002469 : Nat.Prime 89981002469 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 7, 31393, 102367] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_10431317654226233 : Nat.Prime 10431317654226233 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 43, 337, 89981002469] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_89981002469, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_698980957 : Nat.Prime 698980957 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 3, 41, 157, 9049] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_25163314453 : Nat.Prime 25163314453 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 3, 698980957] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_698980957, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_30455310462352619 : Nat.Prime 30455310462352619 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 23, 83, 317, 25163314453] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_25163314453, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2376805313 : Nat.Prime 2376805313 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 7, 131, 40499] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_46805641601089471 : Nat.Prime 46805641601089471 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 5, 11, 3251, 160117, 272477] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1334974771630119375133913077 : Nat.Prime 1334974771630119375133913077 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 2376805313, 46805641601089471] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_2376805313, OMA.A069837.p_46805641601089471, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_956807183006735556612671877222565288607218472423736499060100364528323 : Nat.Prime 956807183006735556612671877222565288607218472423736499060100364528323 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 13, 13, 6674711, 10431317654226233, 30455310462352619, 1334974771630119375133913077] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_6674711, OMA.A069837.p_10431317654226233, OMA.A069837.p_30455310462352619, OMA.A069837.p_1334974771630119375133913077, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_28207728473 : Nat.Prime 28207728473 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 7, 7, 11, 19, 19, 18121] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2104859 : Nat.Prime 2104859 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 7, 19, 41, 193] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_29240701229 : Nat.Prime 29240701229 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 23, 151, 2104859] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2104859, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_120634061 : Nat.Prime 120634061 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 37, 163019] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1196801109724243 : Nat.Prime 1196801109724243 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 11, 191, 787, 120634061] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_120634061, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_34701761 : Nat.Prime 34701761 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 5, 17, 6379] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2082105661 : Nat.Prime 2082105661 := by
  refine OMA.A069837.prime_of_cert _ 10 [2, 2, 3, 5, 34701761] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_34701761, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_595482219047 : Nat.Prime 595482219047 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 11, 13, 2082105661] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_2082105661, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_97494730831251029 : Nat.Prime 97494730831251029 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 11, 61, 61, 595482219047] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_595482219047, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1325309979601 : Nat.Prime 1325309979601 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 719, 56891] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_153305759363717556199 : Nat.Prime 153305759363717556199 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 3, 61, 35117, 1325309979601] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1325309979601, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_8351459 : Nat.Prime 8351459 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 157, 26597] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_113236938211 : Nat.Prime 113236938211 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 5, 11, 941, 364657] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1294362011 : Nat.Prime 1294362011 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 5, 5227, 24763] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_85427892727 : Nat.Prime 85427892727 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 11, 1294362011] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_1294362011, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2041972905859 : Nat.Prime 2041972905859 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 79, 24571, 175327] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3688501 : Nat.Prime 3688501 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 5, 5, 5, 2459] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_25598196941 : Nat.Prime 25598196941 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 347, 3688501] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_3688501, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2236197534178933631951 : Nat.Prime 2236197534178933631951 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 5, 5, 7, 7, 193, 239, 773, 25598196941] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_25598196941, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_45249920696856156622538895076274769556850705789 : Nat.Prime 45249920696856156622538895076274769556850705789 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 29, 85427892727, 2041972905859, 2236197534178933631951] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_85427892727, OMA.A069837.p_2041972905859, OMA.A069837.p_2236197534178933631951, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_56562400871070195778173618845343461946063382236251 : Nat.Prime 56562400871070195778173618845343461946063382236251 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 5, 5, 5, 5, 45249920696856156622538895076274769556850705789] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_45249920696856156622538895076274769556850705789, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_562294101907 : Nat.Prime 562294101907 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 3, 3, 281, 449, 82531] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2249176407629 : Nat.Prime 2249176407629 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 562294101907] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_562294101907, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2887337 : Nat.Prime 2887337 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 233, 1549] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_29624077621 : Nat.Prime 29624077621 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 3, 3, 5, 19, 2887337] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2887337, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1363684279308323976859 : Nat.Prime 1363684279308323976859 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 22343, 343381, 29624077621] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_29624077621, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_10400713 : Nat.Prime 10400713 := by
  refine OMA.A069837.prime_of_cert _ 10 [2, 2, 2, 3, 7, 61909] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_41602853 : Nat.Prime 41602853 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 10400713] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_10400713, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_24961379 : Nat.Prime 24961379 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 13, 960053] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_49922759 : Nat.Prime 49922759 := by
  refine OMA.A069837.prime_of_cert _ 31 [2, 24961379] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, OMA.A069837.p_24961379, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_216691597 : Nat.Prime 216691597 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 3, 11, 29, 18869] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1123841 : Nat.Prime 1123841 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 439] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_56192051 : Nat.Prime 56192051 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 5, 5, 1123841] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_1123841, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_6273460725355507 : Nat.Prime 6273460725355507 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 1483, 12547, 56192051] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_56192051, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_11293561941206028035129758953422737747733 : Nat.Prime 11293561941206028035129758953422737747733 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 41602853, 49922759, 216691597, 6273460725355507] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_41602853, OMA.A069837.p_49922759, OMA.A069837.p_216691597, OMA.A069837.p_6273460725355507, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1372303 : Nat.Prime 1372303 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 3, 3, 43, 197] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_12091319 : Nat.Prime 12091319 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 17, 29, 12263] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1714960139047 : Nat.Prime 1714960139047 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 3, 7, 11, 307, 12091319] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_12091319, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_32594059073728905029 : Nat.Prime 32594059073728905029 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 181, 26251, 1714960139047] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1714960139047, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_17887157 : Nat.Prime 17887157 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 7, 7, 263, 347] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_536614711 : Nat.Prime 536614711 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 5, 17887157] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_17887157, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1118515410143 : Nat.Prime 1118515410143 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 13, 17, 41, 89, 103, 6733] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_430720151168686727 : Nat.Prime 430720151168686727 := by
  refine OMA.A069837.prime_of_cert _ 10 [2, 31, 6211, 1118515410143] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_1118515410143, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_27297421 : Nat.Prime 27297421 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 5, 601, 757] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_79550658677243515357 : Nat.Prime 79550658677243515357 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 3, 3, 7, 7, 7, 41, 41, 53, 883, 27297421] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_27297421, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_11721560163695387073762195631718715578007731896778799349 : Nat.Prime 11721560163695387073762195631718715578007731896778799349 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 37, 53, 27091, 536614711, 430720151168686727, 79550658677243515357] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_536614711, OMA.A069837.p_430720151168686727, OMA.A069837.p_79550658677243515357, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_9933383834705627410682080334551319886798084876607210051369908699799768679147 : Nat.Prime 9933383834705627410682080334551319886798084876607210051369908699799768679147 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 13, 32594059073728905029, 11721560163695387073762195631718715578007731896778799349] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_32594059073728905029, OMA.A069837.p_11721560163695387073762195631718715578007731896778799349, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3160363 : Nat.Prime 3160363 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 29, 41, 443] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_37924357 : Nat.Prime 37924357 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 3160363] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_3160363, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2303591 : Nat.Prime 2303591 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 5, 223, 1033] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_10186479403 : Nat.Prime 10186479403 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 11, 67, 2303591] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2303591, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5541444795233 : Nat.Prime 5541444795233 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 17, 10186479403] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_10186479403, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_13809280429720637 : Nat.Prime 13809280429720637 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 7, 89, 5541444795233] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_5541444795233, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3390061 : Nat.Prime 3390061 := by
  refine OMA.A069837.prime_of_cert _ 10 [2, 2, 3, 5, 56501] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_418308833093 : Nat.Prime 418308833093 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 449, 13093, 17789] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1825499747617853 : Nat.Prime 1825499747617853 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 1091, 418308833093] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_418308833093, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_18117938955127381596761 : Nat.Prime 18117938955127381596761 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 5, 281, 883, 1825499747617853] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1825499747617853, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_250679803383142451772785197 : Nat.Prime 250679803383142451772785197 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 1153, 18117938955127381596761] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_18117938955127381596761, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_570323888326488795934882338309592063 : Nat.Prime 570323888326488795934882338309592063 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 3, 3, 3, 3, 7, 229, 8761, 250679803383142451772785197] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_250679803383142451772785197, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_985942441068646013201953603916335768506973522793 : Nat.Prime 985942441068646013201953603916335768506973522793 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 63743, 3390061, 570323888326488795934882338309592063] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_3390061, OMA.A069837.p_570323888326488795934882338309592063, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2716163 : Nat.Prime 2716163 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 23, 137, 431] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1204139 : Nat.Prime 1204139 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 13, 29, 1597] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_16857947 : Nat.Prime 16857947 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 7, 1204139] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_1204139, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_103170635641 : Nat.Prime 103170635641 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 2, 2, 3, 3, 5, 17, 16857947] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_16857947, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_14158506708827598989198810881 : Nat.Prime 14158506708827598989198810881 := by
  refine OMA.A069837.prime_of_cert _ 13 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 67, 79, 103, 599, 36479, 103170635641] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_103170635641, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_13587931801651 : Nat.Prime 13587931801651 := by
  refine OMA.A069837.prime_of_cert _ 10 [2, 3, 5, 5, 19, 23, 47, 71, 62119] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4348133 : Nat.Prime 4348133 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 41, 26513] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_73006614042689 : Nat.Prime 73006614042689 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 262349, 4348133] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_4348133, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_103168924838877491401046672057 : Nat.Prime 103168924838877491401046672057 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 13, 13587931801651, 73006614042689] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_13587931801651, OMA.A069837.p_73006614042689, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_13232056378616329912948845794916789805607898060846417873192411767 : Nat.Prime 13232056378616329912948845794916789805607898060846417873192411767 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 89, 50891, 14158506708827598989198810881, 103168924838877491401046672057] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_14158506708827598989198810881, OMA.A069837.p_103168924838877491401046672057, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_31687933 : Nat.Prime 31687933 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 3, 17, 155333] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_23956077349 : Nat.Prime 23956077349 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 3, 3, 7, 31687933] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_31687933, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_13589663 : Nat.Prime 13589663 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 307, 22133] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_79771321811 : Nat.Prime 79771321811 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 5, 587, 13589663] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_13589663, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1922329313001479 : Nat.Prime 1922329313001479 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 12049, 79771321811] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_79771321811, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1429609 : Nat.Prime 1429609 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 2, 2, 3, 59567] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1793119 : Nat.Prime 1793119 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 298853] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_456887617759501 : Nat.Prime 456887617759501 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 2, 3, 5, 5, 5, 37, 4591, 1793119] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1793119, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2741325706557007 : Nat.Prime 2741325706557007 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 456887617759501] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_456887617759501, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3991371619 : Nat.Prime 3991371619 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 13, 313, 163487] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_21401734621079 : Nat.Prime 21401734621079 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 7, 383, 3991371619] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_3991371619, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1446286422223276663 : Nat.Prime 1446286422223276663 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 7, 1609, 21401734621079] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_21401734621079, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2162146846754311821376268773272833907694907899093141 : Nat.Prime 2162146846754311821376268773272833907694907899093141 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 5, 17, 10903, 34301, 1429609, 2741325706557007, 1446286422223276663] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1429609, OMA.A069837.p_2741325706557007, OMA.A069837.p_1446286422223276663, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_117300790730114924933305333487597785160264143341601085533 : Nat.Prime 117300790730114924933305333487597785160264143341601085533 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 3, 3, 11, 137, 2162146846754311821376268773272833907694907899093141] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2162146846754311821376268773272833907694907899093141, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1849217 : Nat.Prime 1849217 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 2, 14447] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_22800413 : Nat.Prime 22800413 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 223, 25561] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_222802717383137 : Nat.Prime 222802717383137 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 11, 17, 23, 71, 22800413] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_22800413, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3361951 : Nat.Prime 3361951 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 3, 3, 5, 5, 31, 241] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_94134629 : Nat.Prime 94134629 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 7, 3361951] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_3361951, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_12109579 : Nat.Prime 12109579 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 13, 155251] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_519448310869667 : Nat.Prime 519448310869667 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 19, 37, 30509, 12109579] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_12109579, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_89881349 : Nat.Prime 89881349 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 41, 709, 773] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_108597433261 : Nat.Prime 108597433261 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 5, 2693, 672097] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1106656731032527191671452501459 : Nat.Prime 1106656731032527191671452501459 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 17, 17, 137, 477259, 89881349, 108597433261] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_89881349, OMA.A069837.p_108597433261, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_143887268300117699736714802971042137313480893203769620286053 : Nat.Prime 143887268300117699736714802971042137313480893203769620286053 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 3, 233, 317, 94134629, 519448310869667, 1106656731032527191671452501459] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_94134629, OMA.A069837.p_519448310869667, OMA.A069837.p_1106656731032527191671452501459, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1876217657 : Nat.Prime 1876217657 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 83, 743, 3803] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_26267047199 : Nat.Prime 26267047199 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 7, 1876217657] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_1876217657, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_124455479 : Nat.Prime 124455479 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 7, 179, 49663] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_391226296058417 : Nat.Prime 391226296058417 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 2, 2, 2, 7, 13, 17, 127, 124455479] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_124455479, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2601671 : Nat.Prime 2601671 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 5, 19, 13693] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3098751464603 : Nat.Prime 3098751464603 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 197, 3023, 2601671] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_2601671, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_880045415947253 : Nat.Prime 880045415947253 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 71, 3098751464603] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_3098751464603, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_417846001 : Nat.Prime 417846001 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 2, 2, 2, 3, 5, 5, 5, 11, 13, 487] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_22937846227 : Nat.Prime 22937846227 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 23, 61, 281, 9697] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_21561575453381 : Nat.Prime 21561575453381 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 47, 22937846227] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_22937846227, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_37484025436252047126001939671270053 : Nat.Prime 37484025436252047126001939671270053 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 7, 71, 14593, 143413, 417846001, 21561575453381] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_417846001, OMA.A069837.p_21561575453381, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2698849831410147393072139656331443817 : Nat.Prime 2698849831410147393072139656331443817 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 3, 3, 37484025436252047126001939671270053] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_37484025436252047126001939671270053, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_646030034909804568811226007912107969201886871755838673 : Nat.Prime 646030034909804568811226007912107969201886871755838673 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 17, 880045415947253, 2698849831410147393072139656331443817] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_880045415947253, OMA.A069837.p_2698849831410147393072139656331443817, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4279981 : Nat.Prime 4279981 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 5, 71333] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_18541337 : Nat.Prime 18541337 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 11, 109, 1933] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5320770396217 : Nat.Prime 5320770396217 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 2, 2, 3, 11, 1087, 18541337] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_18541337, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1137503 : Nat.Prime 1137503 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 568751] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_27300073 : Nat.Prime 27300073 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 2, 2, 3, 1137503] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1137503, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_109200293 : Nat.Prime 109200293 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 27300073] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_27300073, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_12985443641803 : Nat.Prime 12985443641803 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 19819, 109200293] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_109200293, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1168689927762271 : Nat.Prime 1168689927762271 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 5, 12985443641803] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_12985443641803, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_11686899277622711 : Nat.Prime 11686899277622711 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 5, 1168689927762271] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_1168689927762271, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1759493 : Nat.Prime 1759493 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 7, 7, 47, 191] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3518987 : Nat.Prime 3518987 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 1759493] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, OMA.A069837.p_1759493, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1080640471 : Nat.Prime 1080640471 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 3, 5, 7, 13, 31, 113, 113] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_928680807967981 : Nat.Prime 928680807967981 := by
  refine OMA.A069837.prime_of_cert _ 10 [2, 2, 3, 5, 14323, 1080640471] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1080640471, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2548543 : Nat.Prime 2548543 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 424757] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_935528772013816541224723 : Nat.Prime 935528772013816541224723 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 37, 41, 137, 571, 18539, 27809, 2548543] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2548543, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_24458581646010712844933238525080008695894172649 : Nat.Prime 24458581646010712844933238525080008695894172649 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 3518987, 928680807967981, 935528772013816541224723] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_3518987, OMA.A069837.p_928680807967981, OMA.A069837.p_935528772013816541224723, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1292251 : Nat.Prime 1292251 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 5, 5, 5, 1723] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_25589177 : Nat.Prime 25589177 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 67, 47741] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2648414397647 : Nat.Prime 2648414397647 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 229, 283, 3677, 5557] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_19555515837380982127 : Nat.Prime 19555515837380982127 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 3, 71, 17333, 2648414397647] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2648414397647, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1438663 : Nat.Prime 1438663 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 347, 691] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_635889047 : Nat.Prime 635889047 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 13, 17, 1438663] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_1438663, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5489815679 : Nat.Prime 5489815679 := by
  refine OMA.A069837.prime_of_cert _ 19 [2, 17, 17, 17, 558703] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_46126860167 : Nat.Prime 46126860167 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 40507, 569369] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_69432271758936083 : Nat.Prime 69432271758936083 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 97, 7759, 46126860167] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_46126860167, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_62498350346590571887301581127550809 : Nat.Prime 62498350346590571887301581127550809 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 89, 421, 547, 5489815679, 69432271758936083] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_5489815679, OMA.A069837.p_69432271758936083, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4271070771161027415364675379838119683772575667441839 : Nat.Prime 4271070771161027415364675379838119683772575667441839 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 277, 64663, 635889047, 62498350346590571887301581127550809] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_635889047, OMA.A069837.p_62498350346590571887301581127550809, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_82716607 : Nat.Prime 82716607 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 3, 7, 7, 43, 727] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_330866429 : Nat.Prime 330866429 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 82716607] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_82716607, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_32810203 : Nat.Prime 32810203 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 3, 881, 2069] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3121087 : Nat.Prime 3121087 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 571, 911] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2902610911 : Nat.Prime 2902610911 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 3, 5, 31, 3121087] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_3121087, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_61738534076971 : Nat.Prime 61738534076971 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 5, 709, 2902610911] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2902610911, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_33285547 : Nat.Prime 33285547 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 3, 3, 7, 173, 509] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_899272271 : Nat.Prime 899272271 := by
  refine OMA.A069837.prime_of_cert _ 14 [2, 5, 13, 41, 168719] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_25826831113321961691560209 : Nat.Prime 25826831113321961691560209 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 2, 2, 2, 3, 3, 3, 191, 10457, 33285547, 899272271] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_33285547, OMA.A069837.p_899272271, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_230307709 : Nat.Prime 230307709 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 47, 408347] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_12436616287 : Nat.Prime 12436616287 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 3, 230307709] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_230307709, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_269324559471059398811 : Nat.Prime 269324559471059398811 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 5, 7, 197, 659, 2383, 12436616287] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_12436616287, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_144390282823624364890553321 : Nat.Prime 144390282823624364890553321 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 5, 13, 1031, 269324559471059398811] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_269324559471059398811, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_649640020968686600525739036902246282750537589167487645649185640117672226903 : Nat.Prime 649640020968686600525739036902246282750537589167487645649185640117672226903 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 43, 32810203, 61738534076971, 25826831113321961691560209, 144390282823624364890553321] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_32810203, OMA.A069837.p_61738534076971, OMA.A069837.p_25826831113321961691560209, OMA.A069837.p_144390282823624364890553321, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2872721 : Nat.Prime 2872721 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 5, 149, 241] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_17236327 : Nat.Prime 17236327 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 2872721] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_2872721, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_25105901 : Nat.Prime 25105901 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 5, 5, 251059] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_50211803 : Nat.Prime 50211803 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 25105901] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, OMA.A069837.p_25105901, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_14862693689 : Nat.Prime 14862693689 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 37, 50211803] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_50211803, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1143551 : Nat.Prime 1143551 := by
  refine OMA.A069837.prime_of_cert _ 17 [2, 5, 5, 22871] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_111859871719 : Nat.Prime 111859871719 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 3, 7, 17, 137, 1143551] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1143551, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_447439486877 : Nat.Prime 447439486877 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 111859871719] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_111859871719, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_588830364730133 : Nat.Prime 588830364730133 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 7, 47, 447439486877] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_447439486877, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_104061263 : Nat.Prime 104061263 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2129, 24439] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_14161027 : Nat.Prime 14161027 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 11, 214561] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1985744172103 : Nat.Prime 1985744172103 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 23371, 14161027] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_14161027, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_142417361 : Nat.Prime 142417361 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 5, 53, 33589] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5981529163 : Nat.Prime 5981529163 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 7, 142417361] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_142417361, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_11149570359833 : Nat.Prime 11149570359833 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 233, 5981529163] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_5981529163, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_668974221589981 : Nat.Prime 668974221589981 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 5, 11149570359833] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_11149570359833, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_613742128695905621742268993866517 : Nat.Prime 613742128695905621742268993866517 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 38501, 1985744172103, 668974221589981] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1985744172103, OMA.A069837.p_668974221589981, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_11580707944009511089949739781403432668058247547 : Nat.Prime 11580707944009511089949739781403432668058247547 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 47, 643, 104061263, 613742128695905621742268993866517] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_104061263, OMA.A069837.p_613742128695905621742268993866517, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_16892504096398887667631331561635882376650570402605647371416572045123733041367567511 : Nat.Prime 16892504096398887667631331561635882376650570402605647371416572045123733041367567511 := by
  refine OMA.A069837.prime_of_cert _ 13 [2, 5, 967, 17236327, 14862693689, 588830364730133, 11580707944009511089949739781403432668058247547] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_17236327, OMA.A069837.p_14862693689, OMA.A069837.p_588830364730133, OMA.A069837.p_11580707944009511089949739781403432668058247547, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7596091 : Nat.Prime 7596091 := by
  refine OMA.A069837.prime_of_cert _ 10 [2, 3, 3, 5, 84401] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_774801283 : Nat.Prime 774801283 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 17, 7596091] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_7596091, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_86777743697 : Nat.Prime 86777743697 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 7, 774801283] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_774801283, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_69394583 : Nat.Prime 69394583 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2659, 13049] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_12312835889188423 : Nat.Prime 12312835889188423 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 7, 7, 53, 59, 193, 69394583] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_69394583, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_12667559 : Nat.Prime 12667559 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 103, 61493] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_9326263 : Nat.Prime 9326263 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 11, 141307] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_14738330723953 : Nat.Prime 14738330723953 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 2, 3, 11, 41, 73, 9326263] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_9326263, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_328384103 : Nat.Prime 328384103 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 37, 113, 173, 227] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_317960347623635291 : Nat.Prime 317960347623635291 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 5, 7, 269, 51421, 328384103] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_328384103, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_408972103 : Nat.Prime 408972103 := by
  refine OMA.A069837.prime_of_cert _ 13 [2, 3, 7, 11, 641, 1381] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4342337086133185901 : Nat.Prime 4342337086133185901 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 5, 1021, 103993, 408972103] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_408972103, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1546639084018372018358838796335923088823398549210958457143 : Nat.Prime 1546639084018372018358838796335923088823398549210958457143 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 12667559, 14738330723953, 317960347623635291, 4342337086133185901] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_12667559, OMA.A069837.p_14738330723953, OMA.A069837.p_317960347623635291, OMA.A069837.p_4342337086133185901, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_262538953 : Nat.Prime 262538953 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 3, 13, 73, 11527] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_49048061 : Nat.Prime 49048061 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 17, 144259] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_8338170371 : Nat.Prime 8338170371 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 5, 17, 49048061] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_49048061, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_19549289 : Nat.Prime 19549289 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 11, 222151] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2165083756751 : Nat.Prime 2165083756751 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 5, 5, 5, 443, 19549289] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_19549289, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4494713879015077 : Nat.Prime 4494713879015077 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 173, 2165083756751] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2165083756751, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_44947138790150771 : Nat.Prime 44947138790150771 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 5, 4494713879015077] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_4494713879015077, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_75286609 : Nat.Prime 75286609 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 2, 2, 2, 3, 17, 257, 359] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4190705191 : Nat.Prime 4190705191 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 5, 7, 17, 17, 23017] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_34372163976583 : Nat.Prime 34372163976583 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 1367, 4190705191] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_4190705191, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_15467473789462351 : Nat.Prime 15467473789462351 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 5, 5, 34372163976583] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_34372163976583, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_185609685473548213 : Nat.Prime 185609685473548213 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 15467473789462351] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_15467473789462351, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3471205189 : Nat.Prime 3471205189 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 11, 73, 360233] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1707097161624087671 : Nat.Prime 1707097161624087671 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 5, 31, 41, 38693, 3471205189] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_3471205189, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_477096913690259011933364999941804682011382141 : Nat.Prime 477096913690259011933364999941804682011382141 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 75286609, 185609685473548213, 1707097161624087671] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_75286609, OMA.A069837.p_185609685473548213, OMA.A069837.p_1707097161624087671, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_17419878219328960696402253038228289256861594844111091997741938278371062350989995171 : Nat.Prime 17419878219328960696402253038228289256861594844111091997741938278371062350989995171 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 5, 11, 59, 983, 15271, 8338170371, 44947138790150771, 477096913690259011933364999941804682011382141] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_8338170371, OMA.A069837.p_44947138790150771, OMA.A069837.p_477096913690259011933364999941804682011382141, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_42679823 : Nat.Prime 42679823 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 29, 43, 109, 157] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_19803437873 : Nat.Prime 19803437873 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 29, 42679823] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_42679823, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_95040476579 : Nat.Prime 95040476579 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 157, 2441, 123997] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5517271 : Nat.Prime 5517271 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 5, 11, 5573] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1357248667 : Nat.Prime 1357248667 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 41, 5517271] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_5517271, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_166559002072248707 : Nat.Prime 166559002072248707 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 4421, 13879, 1357248667] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_1357248667, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_294492353 : Nat.Prime 294492353 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 7, 7, 11, 8537] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_80635131993234743 : Nat.Prime 80635131993234743 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 7, 11, 53, 33547, 294492353] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_294492353, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_141434021516133739223 : Nat.Prime 141434021516133739223 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 877, 80635131993234743] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_80635131993234743, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_145252879874375296133587822364042130816273371203 : Nat.Prime 145252879874375296133587822364042130816273371203 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 3, 3, 3, 11, 743, 4657, 166559002072248707, 141434021516133739223] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_166559002072248707, OMA.A069837.p_141434021516133739223, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_47757741145323173164607695130352213412648644557859897367 : Nat.Prime 47757741145323173164607695130352213412648644557859897367 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 3, 3, 7, 139, 18773, 145252879874375296133587822364042130816273371203] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_145252879874375296133587822364042130816273371203, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2477194033207912992048201146411369309714085193216192876426291 : Nat.Prime 2477194033207912992048201146411369309714085193216192876426291 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 5, 7, 13, 19, 47757741145323173164607695130352213412648644557859897367] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_47757741145323173164607695130352213412648644557859897367, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_26456365911228117530622909056603616328628107817236449237245220366851393447840189 : Nat.Prime 26456365911228117530622909056603616328628107817236449237245220366851393447840189 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 31, 906233, 95040476579, 2477194033207912992048201146411369309714085193216192876426291] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_95040476579, OMA.A069837.p_2477194033207912992048201146411369309714085193216192876426291, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3647827 : Nat.Prime 3647827 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 3, 7, 13, 17, 131] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_14591309 : Nat.Prime 14591309 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3647827] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_3647827, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_29182619 : Nat.Prime 29182619 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 14591309] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, OMA.A069837.p_14591309, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2451339997 : Nat.Prime 2451339997 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 7, 29182619] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_29182619, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_36259651 : Nat.Prime 36259651 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 3, 3, 5, 5, 7, 1279] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_40656101 : Nat.Prime 40656101 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 5, 5, 406561] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_14669251 : Nat.Prime 14669251 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 5, 5, 5, 19559] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3051204209 : Nat.Prime 3051204209 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 13, 14669251] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_14669251, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_44468250141967 : Nat.Prime 44468250141967 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 7, 347, 3051204209] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_3051204209, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_87780325780242859 : Nat.Prime 87780325780242859 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 7, 47, 44468250141967] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_44468250141967, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_21253103 : Nat.Prime 21253103 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 13, 13, 227, 277] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2677890979 : Nat.Prime 2677890979 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 3, 7, 21253103] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_21253103, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1177541 : Nat.Prime 1177541 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 5, 7, 13, 647] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_971662086643 : Nat.Prime 971662086643 := by
  refine OMA.A069837.prime_of_cert _ 19 [2, 3, 13, 71, 149, 1177541] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1177541, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_227368928274463 : Nat.Prime 227368928274463 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 3, 13, 971662086643] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_971662086643, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_640072334824233584326063 : Nat.Prime 640072334824233584326063 := by
  refine OMA.A069837.prime_of_cert _ 19 [2, 3, 15473, 30323, 227368928274463] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_227368928274463, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_229544605592111531976160661798906853557717 : Nat.Prime 229544605592111531976160661798906853557717 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 683, 49019, 2677890979, 640072334824233584326063] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2677890979, OMA.A069837.p_640072334824233584326063, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_6048973668867783513772822583468165267572344748843103380685721942882953 : Nat.Prime 6048973668867783513772822583468165267572344748843103380685721942882953 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 13, 71, 40656101, 87780325780242859, 229544605592111531976160661798906853557717] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_40656101, OMA.A069837.p_87780325780242859, OMA.A069837.p_229544605592111531976160661798906853557717, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_36293842013206701082636935500808991605434068493058620284114331657297719 : Nat.Prime 36293842013206701082636935500808991605434068493058620284114331657297719 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 6048973668867783513772822583468165267572344748843103380685721942882953] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_6048973668867783513772822583468165267572344748843103380685721942882953, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2278489092392592876738231308645109812481189674333472431545093953217638568061016856669 : Nat.Prime 2278489092392592876738231308645109812481189674333472431545093953217638568061016856669 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 223, 647, 36259651, 36293842013206701082636935500808991605434068493058620284114331657297719] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_36259651, OMA.A069837.p_36293842013206701082636935500808991605434068493058620284114331657297719, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_6000301 : Nat.Prime 6000301 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 3, 5, 5, 59, 113] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1152057793 : Nat.Prime 1152057793 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 2, 2, 2, 3, 6000301] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_6000301, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_226730210917126979 : Nat.Prime 226730210917126979 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 17, 19, 304651, 1152057793] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1152057793, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_557192719 : Nat.Prime 557192719 := by
  refine OMA.A069837.prime_of_cert _ 15 [2, 3, 3, 29, 151, 7069] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3659641778393 : Nat.Prime 3659641778393 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 821, 557192719] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_557192719, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_63887663398033 : Nat.Prime 63887663398033 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 2, 2, 2, 3, 3, 67, 7603, 870953] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3228498313 : Nat.Prime 3228498313 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 3, 13, 29, 356819] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1814363 : Nat.Prime 1814363 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 11, 82471] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_874522967 : Nat.Prime 874522967 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 241, 1814363] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_1814363, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_12243321539 : Nat.Prime 12243321539 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 7, 874522967] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_874522967, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2007904732397 : Nat.Prime 2007904732397 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 41, 12243321539] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_12243321539, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1638450261635953 : Nat.Prime 1638450261635953 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 2, 2, 2, 3, 17, 2007904732397] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2007904732397, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3941250242454559017783810823155596826283 : Nat.Prime 3941250242454559017783810823155596826283 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 3, 557, 1531, 4597, 10559, 3228498313, 1638450261635953] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_3228498313, OMA.A069837.p_1638450261635953, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_39168328494946650926177394162543249362351649951152068026439196923724745775927091 : Nat.Prime 39168328494946650926177394162543249362351649951152068026439196923724745775927091 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 5, 7, 11, 19, 4057, 716137, 3659641778393, 63887663398033, 3941250242454559017783810823155596826283] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_3659641778393, OMA.A069837.p_63887663398033, OMA.A069837.p_3941250242454559017783810823155596826283, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_463410631 : Nat.Prime 463410631 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 5, 31, 163, 1019] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4634106311 : Nat.Prime 4634106311 := by
  refine OMA.A069837.prime_of_cert _ 7 [2, 5, 463410631] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_463410631, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_37072850489 : Nat.Prime 37072850489 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 4634106311] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_4634106311, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_68676052321 : Nat.Prime 68676052321 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 2, 2, 2, 2, 3, 3, 5, 73, 653311] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_433390183 : Nat.Prime 433390183 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 131, 551387] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1232561680453 : Nat.Prime 1232561680453 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 3, 79, 433390183] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_433390183, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1735609544219643797 : Nat.Prime 1735609544219643797 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 11, 32003, 1232561680453] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1232561680453, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_16659997 : Nat.Prime 16659997 := by
  refine OMA.A069837.prime_of_cert _ 19 [2, 2, 3, 47, 109, 271] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3209500574538617 : Nat.Prime 3209500574538617 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 17, 661, 2143, 16659997] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_16659997, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_812510252185958723538983 : Nat.Prime 812510252185958723538983 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 17, 1151, 6469, 3209500574538617] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_3209500574538617, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_42505577 : Nat.Prime 42505577 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 17, 53, 5897] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_23293056197 : Nat.Prime 23293056197 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 137, 42505577] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_42505577, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_584192671817 : Nat.Prime 584192671817 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 13, 191, 937, 31387] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_344673676372031 : Nat.Prime 344673676372031 := by
  refine OMA.A069837.prime_of_cert _ 13 [2, 5, 59, 584192671817] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_584192671817, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3794704205073003566668287577979 : Nat.Prime 3794704205073003566668287577979 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 7, 7, 7, 13, 53, 23293056197, 344673676372031] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_23293056197, OMA.A069837.p_344673676372031, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_8131309 : Nat.Prime 8131309 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 101, 6709] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_39332475943 : Nat.Prime 39332475943 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 53773, 121909] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_778781365223 : Nat.Prime 778781365223 := by
  refine OMA.A069837.prime_of_cert _ 14 [2, 7, 37, 67, 3457, 6491] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4871323 : Nat.Prime 4871323 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 277, 977] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1320287 : Nat.Prime 1320287 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 11, 60013] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_10933098353 : Nat.Prime 10933098353 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 11, 31, 211, 9497] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_10589003 : Nat.Prime 10589003 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 29, 79, 2311] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_21178007 : Nat.Prime 21178007 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 10589003] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, OMA.A069837.p_10589003, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2754345637 : Nat.Prime 2754345637 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 3, 7, 107, 102149] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_4572213757421 : Nat.Prime 4572213757421 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 5, 83, 2754345637] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2754345637, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_231230935404857876993437 : Nat.Prime 231230935404857876993437 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 3, 199, 21178007, 4572213757421] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_21178007, OMA.A069837.p_4572213757421, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2997325267373590735509271445214989124760487 : Nat.Prime 2997325267373590735509271445214989124760487 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 449, 1320287, 10933098353, 231230935404857876993437] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_1320287, OMA.A069837.p_10933098353, OMA.A069837.p_231230935404857876993437, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1953863182581175460008269359688145275984312493974006329293987 : Nat.Prime 1953863182581175460008269359688145275984312493974006329293987 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 133673, 166847, 4871323, 2997325267373590735509271445214989124760487] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_4871323, OMA.A069837.p_2997325267373590735509271445214989124760487, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_1364480353555563882496774907338216253483644630166747320062455821451 : Nat.Prime 1364480353555563882496774907338216253483644630166747320062455821451 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 5, 5, 13967, 1953863182581175460008269359688145275984312493974006329293987] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1953863182581175460008269359688145275984312493974006329293987, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_553235273 : Nat.Prime 553235273 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 193, 358313] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7255535533 : Nat.Prime 7255535533 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 7, 2593, 33311] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_55323355573 : Nat.Prime 55323355573 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 3, 3, 241, 6376597] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_6376597, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_223725737233 : Nat.Prime 223725737233 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 2, 3, 3, 3, 59, 8777689] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_8777689, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3553237223773 : Nat.Prime 3553237223773 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 101, 2931713881] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2931713881, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_57553753752337 : Nat.Prime 57553753752337 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 2, 3, 17, 6047, 11663893] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_11663893, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_323255735552357 : Nat.Prime 323255735552357 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 71, 1289, 1301, 678731] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2733522325772573 : Nat.Prime 2733522325772573 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 18307, 193057, 193357] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_35322277722373573 : Nat.Prime 35322277722373573 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 7, 2707, 13903, 11173073] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_11173073, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_357325275532327723 : Nat.Prime 357325275532327723 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 3, 3, 23, 287701510090441] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_287701510090441, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3737277377533227553 : Nat.Prime 3737277377533227553 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 2, 2, 3, 43, 191, 2053, 2308837283] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2308837283, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_27722355772532537777 : Nat.Prime 27722355772532537777 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 11, 83, 1897751627363947] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1897751627363947, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_233573757375522537223 : Nat.Prime 233573757375522537223 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 17, 37, 73, 847811476415861] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_847811476415861, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3252223255255755253327 : Nat.Prime 3252223255255755253327 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 3, 3, 3, 3, 3, 7, 23, 23, 43, 14008791107243] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_14008791107243, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_32773222233533523722737 : Nat.Prime 32773222233533523722737 := by
  refine OMA.A069837.prime_of_cert _ 15 [2, 2, 2, 2, 3, 7, 37, 131, 151, 4186183, 31835501] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_4186183, OMA.A069837.p_31835501, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_377557277225327523353273 : Nat.Prime 377557277225327523353273 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 1297, 4211381897, 8640288751] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_4211381897, OMA.A069837.p_8640288751, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3375573373733753352327533 : Nat.Prime 3375573373733753352327533 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3571, 57835499, 4086045741227] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_57835499, OMA.A069837.p_4086045741227, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_33252522522377725257755737 : Nat.Prime 33252522522377725257755737 := by
  refine OMA.A069837.prime_of_cert _ 11 [2, 2, 2, 3, 7, 17, 11643040098871752541231] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_11643040098871752541231, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_257233255557222777327727553 : Nat.Prime 257233255557222777327727553 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 4019269618081605895745743] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_4019269618081605895745743, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7753522232757222553333525753 : Nat.Prime 7753522232757222553333525753 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 3, 1993, 2677, 5711, 511039, 20747507017] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_20747507017, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_25533535555235237525553322727 : Nat.Prime 25533535555235237525553322727 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 13, 63113, 15560329247805363472327] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_15560329247805363472327, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_577575577732552537753723325227 : Nat.Prime 577575577732552537753723325227 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 397, 8814912641047, 27507368875669] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_8814912641047, OMA.A069837.p_27507368875669, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3532277252557752572523273237533 : Nat.Prime 3532277252557752572523273237533 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 17, 23, 1039, 140368291799, 15485793845033] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_140368291799, OMA.A069837.p_15485793845033, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_55277757772373772232723277273537 : Nat.Prime 55277757772373772232723277273537 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 53, 109639, 295459, 12113993, 41528377831] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_12113993, OMA.A069837.p_41528377831, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_257727553773753235753522335557573 : Nat.Prime 257727553773753235753522335557573 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 685441123, 94000616947866299726491] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_685441123, OMA.A069837.p_94000616947866299726491, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5272373357325375777727273273555273 : Nat.Prime 5272373357325375777727273273555273 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 3, 219682223221890657405303053064803] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_219682223221890657405303053064803, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_52522525723537333732257552323335723 : Nat.Prime 52522525723537333732257552323335723 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 7, 31, 53, 1504762735891, 505813854650423057] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1504762735891, OMA.A069837.p_505813854650423057, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_352777227752733225737573523535357523 : Nat.Prime 352777227752733225737573523535357523 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 7, 13, 159347, 1302282555443, 9340713263381651] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1302282555443, OMA.A069837.p_9340713263381651, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3223322535223555272777577737523522223 : Nat.Prime 3223322535223555272777577737523522223 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 5623, 52551797, 2013756499, 2708389734462319] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_52551797, OMA.A069837.p_2013756499, OMA.A069837.p_2708389734462319, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_23725552233555535775237223352322257753 : Nat.Prime 23725552233555535775237223352322257753 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 3, 71, 45001016885955397, 309402922643692979] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_45001016885955397, OMA.A069837.p_309402922643692979, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_555557752553752333333552235557573553357 : Nat.Prime 555557752553752333333552235557573553357 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 11, 151, 330607, 34814629577149, 7264835169932693] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_34814629577149, OMA.A069837.p_7264835169932693, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7525272277235333325753533772277337573537 : Nat.Prime 7525272277235333325753533772277337573537 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 61609, 1226663, 2835260648173, 1097513381604103] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1226663, OMA.A069837.p_2835260648173, OMA.A069837.p_1097513381604103, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_55332777723325553757775225535237553777253 : Nat.Prime 55332777723325553757775225535237553777253 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 3, 1361, 16141, 3147603951133, 22228559889892654729] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_3147603951133, OMA.A069837.p_22228559889892654729, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_325225232257553357733733553373333353755223 : Nat.Prime 325225232257553357733733553373333353755223 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 248430415260437, 654560014152474174553219903] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, OMA.A069837.p_248430415260437, OMA.A069837.p_654560014152474174553219903, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7352223752525555777335752572753225553252353 : Nat.Prime 7352223752525555777335752572753225553252353 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 205211, 249888324353, 35003555970503370860539] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_249888324353, OMA.A069837.p_35003555970503370860539, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_27775725237335357752575253737755337253577527 : Nat.Prime 27775725237335357752575253737755337253577527 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 5119, 19531, 46302511411208716233560789232105989] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_46302511411208716233560789232105989, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_535353557575227722735337722257227222337322777 : Nat.Prime 535353557575227722735337722257227222337322777 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 139, 163, 27962302734876677, 105627102847534466154823] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_27962302734876677, OMA.A069837.p_105627102847534466154823, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7352733272253722723553727725532723555572233333 : Nat.Prime 7352733272253722723553727725532723555572233333 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 23, 120192001, 664944531781651694213332206323700971] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_120192001, OMA.A069837.p_664944531781651694213332206323700971, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_53753272232275773357573255752737575225733253723 : Nat.Prime 53753272232275773357573255752737575225733253723 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 33959501392217, 791432000303090490520145892486133] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, OMA.A069837.p_33959501392217, OMA.A069837.p_791432000303090490520145892486133, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_237235527775335737533375227325353377525377533523 : Nat.Prime 237235527775335737533375227325353377525377533523 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 3, 3, 17, 37, 79, 330721, 267329237314867723392258621483728113] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_267329237314867723392258621483728113, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7772532222572235553525333237275725277322232322727 : Nat.Prime 7772532222572235553525333237275725277322232322727 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 3, 7, 31, 1453, 33409, 40992197586846872991670242836081857823] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_40992197586846872991670242836081857823, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_32233227222233353723273332323357357535372573752257 : Nat.Prime 32233227222233353723273332323357357535372573752257 := by
  refine OMA.A069837.prime_of_cert _ 10 [2, 2, 2, 2, 2, 2, 3, 17, 89, 541, 2699, 75991231609091471931504039444402340579] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_75991231609091471931504039444402340579, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_572733253233233552732272553532232355333552772772577 : Nat.Prime 572733253233233552732272553532232355333552772772577 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 43, 12413, 30097, 1114125210739784598429791251847690865241] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1114125210739784598429791251847690865241, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3325277255533727777373737572277775735775727777533753 : Nat.Prime 3325277255533727777373737572277775735775727777533753 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 3, 7068511, 19601471792372112135625980093719972375698643] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_7068511, OMA.A069837.p_19601471792372112135625980093719972375698643, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_23527722333373773727272272255375722275355537255553357 : Nat.Prime 23527722333373773727272272255375722275355537255553357 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 17, 257, 1657, 812484980984483651111636514053508136457493883] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_812484980984483651111636514053508136457493883, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_353732533225327537233575353225573257572737272233332253 : Nat.Prime 353732533225327537233575353225573257572737272233332253 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 29, 59, 1069, 156817, 1237163099, 249210994977110051757774472850279] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1237163099, OMA.A069837.p_249210994977110051757774472850279, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7722557737355523553227753237737377537527527372753732257 : Nat.Prime 7722557737355523553227753237737377537527527372753732257 := by
  refine OMA.A069837.prime_of_cert _ 10 [2, 2, 2, 2, 2, 3, 7, 97, 480751847, 66639824995822993, 3697986720991333436119879] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_480751847, OMA.A069837.p_66639824995822993, OMA.A069837.p_3697986720991333436119879, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_22555355252275573775575727572327755732535732755327323737 : Nat.Prime 22555355252275573775575727572327755732535732755327323737 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 3, 17, 307, 5261, 6653, 72711361, 70755961042335136309253853054051787] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_72711361, OMA.A069837.p_70755961042335136309253853054051787, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_725253273757277755353522555533577737373223555773335277727 : Nat.Prime 725253273757277755353522555533577737373223555773335277727 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 3, 9371, 4768007689545246383, 2705300809456697258526515391569297] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_4768007689545246383, OMA.A069837.p_2705300809456697258526515391569297, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5252335337773227755337535533323727572375235737233735577357 : Nat.Prime 5252335337773227755337535533323727572375235737233735577357 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 7, 13, 13, 13, 30949, 7607939, 126000618652892461, 2877915495138674377526171] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_7607939, OMA.A069837.p_126000618652892461, OMA.A069837.p_2877915495138674377526171, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_23232573737755253223727255235222253322753735532333257353553 : Nat.Prime 23232573737755253223727255235222253322753735532333257353553 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 2, 3, 3, 11, 11, 29, 37, 67, 6037, 3072230251962387953714776107328446843091217819] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_3072230251962387953714776107328446843091217819, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_373572725373232275732273235355722337773227322572737353335227 : Nat.Prime 373572725373232275732273235355722337773227322572737353335227 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 11483, 22013, 175573, 4208747164006506806085190331909159035116358439] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_4208747164006506806085190331909159035116358439, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5275357332537773322752325222737732527737337225523575352523533 : Nat.Prime 5275357332537773322752325222737732527737337225523575352523533 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 283, 3697, 26206782041537707, 32048185214730551, 1500855449273797364669] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_26206782041537707, OMA.A069837.p_32048185214730551, OMA.A069837.p_1500855449273797364669, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_35232232533257357223235773373372527335322725272522332275373277 : Nat.Prime 35232232533257357223235773373372527335322725272522332275373277 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 7, 2772529, 215321329, 702583147583823821382511785962891753739048379] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2772529, OMA.A069837.p_215321329, OMA.A069837.p_702583147583823821382511785962891753739048379, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_755352552577272355757322555532277337732273772733733233233755353 : Nat.Prime 755352552577272355757322555532277337732273772733733233233755353 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 13, 5580844739383, 48628789415863481639, 26762270940318283247675032999] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_5580844739383, OMA.A069837.p_48628789415863481639, OMA.A069837.p_26762270940318283247675032999, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7727757573277775233323353575323753277322252372573757273375522233 : Nat.Prime 7727757573277775233323353575323753277322252372573757273375522233 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 13, 74305361281517069551186092070420704589637042043978435320918483] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_74305361281517069551186092070420704589637042043978435320918483, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_52357225753553237223257357253725527335377535733373575522227733553 : Nat.Prime 52357225753553237223257357253725527335377535733373575522227733553 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 337, 1741, 7307, 59419, 3948019781567372261, 3253750186694168021779079037307] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_3948019781567372261, OMA.A069837.p_3253750186694168021779079037307, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_232573323527375323522557777273337755352355572735237322355552523273 : Nat.Prime 232573323527375323522557777273337755352355572735237322355552523273 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 3, 47, 181, 3834252206704319, 3343479448389804946253, 88857254501333809106347] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_3834252206704319, OMA.A069837.p_3343479448389804946253, OMA.A069837.p_88857254501333809106347, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2755375527557525733227773753355373273525255777553355537737577355577 : Nat.Prime 2755375527557525733227773753355373273525255777553355537737577355577 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 3, 3, 3, 3, 7, 31, 2854658113, 6864232015155189865683501802508974104669912596316047] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2854658113, OMA.A069837.p_6864232015155189865683501802508974104669912596316047, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_35523755525532535755227557527775377575535737537277572353233275523523 : Nat.Prime 35523755525532535755227557527775377575535737537277572353233275523523 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 11, 17, 17, 101, 308887, 326497, 45819373, 629561505967, 498125388301283, 12724798381173859] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_45819373, OMA.A069837.p_629561505967, OMA.A069837.p_498125388301283, OMA.A069837.p_12724798381173859, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_357257775225237273552773227252335232773373522775535377255537333222327 : Nat.Prime 357257775225237273552773227252335232773373522775535377255537333222327 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 7, 169843, 150247066503113915100068562164694635118219903413124968881150463] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_150247066503113915100068562164694635118219903413124968881150463, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5732233272777325533377522573552337352232327325373727232225732372332357 : Nat.Prime 5732233272777325533377522573552337352232327325373727232225732372332357 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 13, 3769, 29247878812872857181957684008981862931568908940209233382787376637] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_29247878812872857181957684008981862931568908940209233382787376637, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_77233577322572732375325335772555577252725735233333535557235732552575327 : Nat.Prime 77233577322572732375325335772555577252725735233333535557235732552575327 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 929, 725981, 26579758057476153961195571, 2154190782283977834879604761278501497] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_26579758057476153961195571, OMA.A069837.p_2154190782283977834879604761278501497, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_723235757237727727572525525572323272335257532575753577533332257575275773 : Nat.Prime 723235757237727727572525525572323272335257532575753577533332257575275773 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 97, 257418059, 28071479833633770577, 257954937523966298076617921894432984180333] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_257418059, OMA.A069837.p_28071479833633770577, OMA.A069837.p_257954937523966298076617921894432984180333, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5373553723735755727527225277332527255733572752557727332272523353357227733 : Nat.Prime 5373553723735755727527225277332527255733572752557727332272523353357227733 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 11, 5944061, 697341767, 741833267143, 2451186210877, 3912680389537, 4141169431592444567] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_5944061, OMA.A069837.p_697341767, OMA.A069837.p_741833267143, OMA.A069837.p_2451186210877, OMA.A069837.p_3912680389537, OMA.A069837.p_4141169431592444567, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_37275225727533322523373323335225225353737723222255522722535777773555557733 : Nat.Prime 37275225727533322523373323335225225353737723222255522722535777773555557733 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 19, 211, 12757, 296680138219, 9100054061327, 22496863809778477990362545814490967849219] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_296680138219, OMA.A069837.p_9100054061327, OMA.A069837.p_22496863809778477990362545814490967849219, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_233322252333522332757323372275322272552535373552522253333337723257732575533 : Nat.Prime 233322252333522332757323372275322272552535373552522253333337723257732575533 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 11, 13, 43, 239, 169457, 47370751, 380093047777, 234409025774416676627, 55495751316424233544501] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_47370751, OMA.A069837.p_380093047777, OMA.A069837.p_234409025774416676627, OMA.A069837.p_55495751316424233544501, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3532272732737272377555727535723725327773755535323527232257732555332335777557 : Nat.Prime 3532272732737272377555727535723725327773755535323527232257732555332335777557 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 11, 13, 13, 3307, 560837, 85373432037363538755441555403564079562446957159483009834388523] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_85373432037363538755441555403564079562446957159483009834388523, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_53375375527777352257723735232553273357372252372753753237332725232523535273733 : Nat.Prime 53375375527777352257723735232553273357372252372753753237332725232523535273733 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 19, 229, 271, 1301, 1004033, 6512861, 1330226161777458751615172534981058025597153799531980721] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1004033, OMA.A069837.p_6512861, OMA.A069837.p_1330226161777458751615172534981058025597153799531980721, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_527553532232555557552777325735552257723335273375232772755253235322532323222333 : Nat.Prime 527553532232555557552777325735552257723335273375232772755253235322532323222333 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 231919, 63408013, 9633459738803, 282290330733146741, 1099326067425543878925385857454681] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_63408013, OMA.A069837.p_9633459738803, OMA.A069837.p_282290330733146741, OMA.A069837.p_1099326067425543878925385857454681, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5373223325373377237777725335727527727353373372222337755553575537555772552537237 : Nat.Prime 5373223325373377237777725335727527727353373372222337755553575537555772552537237 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 11, 89, 156767071366177, 8752605677469203029522809601189352595352187098665104895479623] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_156767071366177, OMA.A069837.p_8752605677469203029522809601189352595352187098665104895479623, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_33737732335557233377772533777325272552355535255355352325723253355575772577577327 : Nat.Prime 33737732335557233377772533777325272552355535255355352325723253355575772577577327 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 70879, 82913, 956807183006735556612671877222565288607218472423736499060100364528323] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_956807183006735556612671877222565288607218472423736499060100364528323, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_532753272352572575772723232535753275727577337332752553577227525555357372522257233 : Nat.Prime 532753272352572575772723232535753275727577337332752553577227525555357372522257233 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 2, 3, 3, 250753, 28207728473, 29240701229, 1196801109724243, 97494730831251029, 153305759363717556199] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_28207728473, OMA.A069837.p_29240701229, OMA.A069837.p_1196801109724243, OMA.A069837.p_97494730831251029, OMA.A069837.p_153305759363717556199, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3272537723323537757555557523723225237322775757523725322373725773227337573327327777 : Nat.Prime 3272537723323537757555557523723225237322775757523725322373725773227337573327327777 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 7, 11, 92377, 268783, 8351459, 113236938211, 56562400871070195778173618845343461946063382236251] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_8351459, OMA.A069837.p_113236938211, OMA.A069837.p_56562400871070195778173618845343461946063382236251, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_27732227337377772375725555555733255575322735335227237737553727577377735532235252357 : Nat.Prime 27732227337377772375725555555733255575322735335227237737553727577377735532235252357 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 2333, 28597, 2249176407629, 1363684279308323976859, 11293561941206028035129758953422737747733] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2249176407629, OMA.A069837.p_1363684279308323976859, OMA.A069837.p_11293561941206028035129758953422737747733, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_572527722333757537727572537352522757253732235357753575355253352375375522223377552723 : Nat.Prime 572527722333757537727572537352522757253732235357753575355253352375375522223377552723 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 7, 1372303, 9933383834705627410682080334551319886798084876607210051369908699799768679147] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_1372303, OMA.A069837.p_9933383834705627410682080334551319886798084876607210051369908699799768679147, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7723252572375357272235532773235232257227227235732772555325773732357335522777735377257 : Nat.Prime 7723252572375357272235532773235232257227227235732772555325773732357335522777735377257 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 3, 13, 41, 47, 89, 443, 631, 37924357, 13809280429720637, 985942441068646013201953603916335768506973522793] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_37924357, OMA.A069837.p_13809280429720637, OMA.A069837.p_985942441068646013201953603916335768506973522793, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_27353732325235737235353777535777535222557777373332272755253523237257725733277753273253 : Nat.Prime 27353732325235737235353777535777535222557777373332272755253523237257725733277753273253 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 7, 7, 17, 31, 30637, 240503, 2716163, 13232056378616329912948845794916789805607898060846417873192411767] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_2716163, OMA.A069837.p_13232056378616329912948845794916789805607898060846417873192411767, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_752232535755222352333735222573222725335723255272232257373357322733225533733552773335323 : Nat.Prime 752232535755222352333735222573222725335723255272232257373357322733225533733552773335323 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 3, 23209, 23956077349, 1922329313001479, 117300790730114924933305333487597785160264143341601085533] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_23956077349, OMA.A069837.p_1922329313001479, OMA.A069837.p_117300790730114924933305333487597785160264143341601085533, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2732232232337237755332732533772235237575735522322373333725772527325232537322335725725753 : Nat.Prime 2732232232337237755332732533772235237575735522322373333725772527325232537322335725725753 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 2, 3, 107, 131, 137, 1849217, 222802717383137, 143887268300117699736714802971042137313480893203769620286053] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1849217, OMA.A069837.p_222802717383137, OMA.A069837.p_143887268300117699736714802971042137313480893203769620286053, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_57253723553723727353252522277375252725737733357752773373723522572232337275373723232272527 : Nat.Prime 57253723553723727353252522277375252725737733357752773373723522572232337275373723232272527 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 3, 13, 463, 238801, 26267047199, 391226296058417, 646030034909804568811226007912107969201886871755838673] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_26267047199, OMA.A069837.p_391226296058417, OMA.A069837.p_646030034909804568811226007912107969201886871755838673, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_527233327272577222773752252737377573327725735725225357572255235253537737732577275537277723 : Nat.Prime 527233327272577222773752252737377573327725735725225357572255235253537737732577275537277723 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 379, 106853, 4279981, 5320770396217, 11686899277622711, 24458581646010712844933238525080008695894172649] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_4279981, OMA.A069837.p_5320770396217, OMA.A069837.p_11686899277622711, OMA.A069837.p_24458581646010712844933238525080008695894172649, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_2753335235572353357777233377752273223552232527733772727572252523572577733773752737572257377 : Nat.Prime 2753335235572353357777233377752273223552232527733772727572252523572577733773752737572257377 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 2, 31153, 1292251, 25589177, 19555515837380982127, 4271070771161027415364675379838119683772575667441839] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_1292251, OMA.A069837.p_25589177, OMA.A069837.p_19555515837380982127, OMA.A069837.p_4271070771161027415364675379838119683772575667441839, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_25755737275325357255232353573323575325227323377353523777322723537322527733532377222555733553 : Nat.Prime 25755737275325357255232353573323575325227323377353523777322723537322527733532377222555733553 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 1627, 4603, 330866429, 649640020968686600525739036902246282750537589167487645649185640117672226903] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_330866429, OMA.A069837.p_649640020968686600525739036902246282750537589167487645649185640117672226903, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_337237353573322337233773223377522352233725533725753273255323355232273235577233325372257235757 : Nat.Prime 337237353573322337233773223377522352233725533725753273255323355232273235577233325372257235757 := by
  refine OMA.A069837.prime_of_cert _ 5 [2, 2, 3, 397, 1289, 3251, 16892504096398887667631331561635882376650570402605647371416572045123733041367567511] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_16892504096398887667631331561635882376650570402605647371416572045123733041367567511, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_7555757557735272235777732222327777277233233225275375737527755235523327327372323337773757737233 : Nat.Prime 7555757557735272235777732222327777277233233225275375737527755235523327327372323337773757737233 := by
  refine OMA.A069837.prime_of_cert _ 3 [2, 2, 2, 2, 7, 17, 359, 6689, 86777743697, 12312835889188423, 1546639084018372018358838796335923088823398549210958457143] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_86777743697, OMA.A069837.p_12312835889188423, OMA.A069837.p_1546639084018372018358838796335923088823398549210958457143, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_27275737257333533553532372735323233353552353775352553377527222552532377725575232327572277523333 : Nat.Prime 27275737257333533553532372735323233353552353775352553377527222552532377725575232327572277523333 := by
  refine OMA.A069837.prime_of_cert _ 6 [2, 2, 3, 7, 71, 262538953, 17419878219328960696402253038228289256861594844111091997741938278371062350989995171] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_262538953, OMA.A069837.p_17419878219328960696402253038228289256861594844111091997741938278371062350989995171, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_723327327237555257237322755777552555273273272252333322553527755225577725372735235553777353722237 : Nat.Prime 723327327237555257237322755777552555273273272252333322553527755225577725372735235553777353722237 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 3, 11, 10459, 19803437873, 26456365911228117530622909056603616328628107817236449237245220366851393447840189] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_19803437873, OMA.A069837.p_26456365911228117530622909056603616328628107817236449237245220366851393447840189, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_3373552272725755572552573252775323375322555275537575353555373323253727537737777523775337277555773 : Nat.Prime 3373552272725755572552573252775323375322555275537575353555373323253727537737777523775337277555773 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 151, 2451339997, 2278489092392592876738231308645109812481189674333472431545093953217638568061016856669] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, OMA.A069837.p_2451339997, OMA.A069837.p_2278489092392592876738231308645109812481189674333472431545093953217638568061016856669, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_35522573523722275553355735223275322353575523727233772723737753557752553575257327232552535572352357 : Nat.Prime 35522573523722275553355735223275322353575523727233772723737753557752553575257327232552535572352357 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 226730210917126979, 39168328494946650926177394162543249362351649951152068026439196923724745775927091] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, OMA.A069837.p_226730210917126979, OMA.A069837.p_39168328494946650926177394162543249362351649951152068026439196923724745775927091, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_522253777353553737222735253323222753727335577555252525233332333755533535732552223327753333552733533 : Nat.Prime 522253777353553737222735253323222753727335577555252525233332333755533535732552223327753333552733533 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 7, 37, 37, 37072850489, 68676052321, 1735609544219643797, 812510252185958723538983, 3794704205073003566668287577979] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_37072850489, OMA.A069837.p_68676052321, OMA.A069837.p_1735609544219643797, OMA.A069837.p_812510252185958723538983, OMA.A069837.p_3794704205073003566668287577979, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.p_5523335225352273577225777275235353753237375555755327225255227575572535522732525533523222352557253253 : Nat.Prime 5523335225352273577225777275235353753237375555755327225255227575572535522732525533523222352557253253 := by
  refine OMA.A069837.prime_of_cert _ 2 [2, 2, 17, 239, 8131309, 39332475943, 778781365223, 1364480353555563882496774907338216253483644630166747320062455821451] ?_ (by norm_num) (by reduce_mod_char) ?_
  · simp only [List.forall_mem_cons]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, OMA.A069837.p_8131309, OMA.A069837.p_39332475943, OMA.A069837.p_778781365223, OMA.A069837.p_1364480353555563882496774907338216253483644630166747320062455821451, ?_⟩; simp
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide)

lemma OMA.A069837.w_1 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 1 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩

lemma OMA.A069837.w_2 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 2 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩

lemma OMA.A069837.w_3 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 3 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨727, by norm_num, by norm_num, by norm_num⟩

lemma OMA.A069837.w_4 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 4 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨5737, by norm_num, by norm_num, by norm_num⟩

lemma OMA.A069837.w_5 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 5 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨32353, by norm_num, by norm_num, by norm_num⟩

lemma OMA.A069837.w_6 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 6 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨722723, by norm_num, by norm_num, by norm_num⟩

lemma OMA.A069837.w_7 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 7 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨5573723, by norm_num, by norm_num, by norm_num⟩

lemma OMA.A069837.w_8 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 8 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨35773223, by norm_num, by norm_num, by norm_num⟩

lemma OMA.A069837.w_9 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 9 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨553235273, OMA.A069837.p_553235273, by norm_num, by norm_num⟩

lemma OMA.A069837.w_10 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 10 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨7255535533, OMA.A069837.p_7255535533, by norm_num, by norm_num⟩

lemma OMA.A069837.w_11 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 11 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨55323355573, OMA.A069837.p_55323355573, by norm_num, by norm_num⟩

lemma OMA.A069837.w_12 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 12 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨223725737233, OMA.A069837.p_223725737233, by norm_num, by norm_num⟩

lemma OMA.A069837.w_13 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 13 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨3553237223773, OMA.A069837.p_3553237223773, by norm_num, by norm_num⟩

lemma OMA.A069837.w_14 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 14 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨57553753752337, OMA.A069837.p_57553753752337, by norm_num, by norm_num⟩

lemma OMA.A069837.w_15 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 15 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨323255735552357, OMA.A069837.p_323255735552357, by norm_num, by norm_num⟩

lemma OMA.A069837.w_16 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 16 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨2733522325772573, OMA.A069837.p_2733522325772573, by norm_num, by norm_num⟩

lemma OMA.A069837.w_17 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 17 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨35322277722373573, OMA.A069837.p_35322277722373573, by norm_num, by norm_num⟩

lemma OMA.A069837.w_18 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 18 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨357325275532327723, OMA.A069837.p_357325275532327723, by norm_num, by norm_num⟩

lemma OMA.A069837.w_19 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 19 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨3737277377533227553, OMA.A069837.p_3737277377533227553, by norm_num, by norm_num⟩

lemma OMA.A069837.w_20 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 20 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨27722355772532537777, OMA.A069837.p_27722355772532537777, by norm_num, by norm_num⟩

lemma OMA.A069837.w_21 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 21 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨233573757375522537223, OMA.A069837.p_233573757375522537223, by norm_num, by norm_num⟩

lemma OMA.A069837.w_22 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 22 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨3252223255255755253327, OMA.A069837.p_3252223255255755253327, by norm_num, by norm_num⟩

lemma OMA.A069837.w_23 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 23 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨32773222233533523722737, OMA.A069837.p_32773222233533523722737, by norm_num, by norm_num⟩

lemma OMA.A069837.w_24 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 24 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨377557277225327523353273, OMA.A069837.p_377557277225327523353273, by norm_num, by norm_num⟩

lemma OMA.A069837.w_25 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 25 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨3375573373733753352327533, OMA.A069837.p_3375573373733753352327533, by norm_num, by norm_num⟩

lemma OMA.A069837.w_26 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 26 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨33252522522377725257755737, OMA.A069837.p_33252522522377725257755737, by norm_num, by norm_num⟩

lemma OMA.A069837.w_27 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 27 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨257233255557222777327727553, OMA.A069837.p_257233255557222777327727553, by norm_num, by norm_num⟩

lemma OMA.A069837.w_28 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 28 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨7753522232757222553333525753, OMA.A069837.p_7753522232757222553333525753, by norm_num, by norm_num⟩

lemma OMA.A069837.w_29 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 29 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨25533535555235237525553322727, OMA.A069837.p_25533535555235237525553322727, by norm_num, by norm_num⟩

lemma OMA.A069837.w_30 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 30 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨577575577732552537753723325227, OMA.A069837.p_577575577732552537753723325227, by norm_num, by norm_num⟩

lemma OMA.A069837.w_31 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 31 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨3532277252557752572523273237533, OMA.A069837.p_3532277252557752572523273237533, by norm_num, by norm_num⟩

lemma OMA.A069837.w_32 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 32 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨55277757772373772232723277273537, OMA.A069837.p_55277757772373772232723277273537, by norm_num, by norm_num⟩

lemma OMA.A069837.w_33 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 33 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨257727553773753235753522335557573, OMA.A069837.p_257727553773753235753522335557573, by norm_num, by norm_num⟩

lemma OMA.A069837.w_34 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 34 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨5272373357325375777727273273555273, OMA.A069837.p_5272373357325375777727273273555273, by norm_num, by norm_num⟩

lemma OMA.A069837.w_35 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 35 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨52522525723537333732257552323335723, OMA.A069837.p_52522525723537333732257552323335723, by norm_num, by norm_num⟩

lemma OMA.A069837.w_36 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 36 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨352777227752733225737573523535357523, OMA.A069837.p_352777227752733225737573523535357523, by norm_num, by norm_num⟩

lemma OMA.A069837.w_37 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 37 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨3223322535223555272777577737523522223, OMA.A069837.p_3223322535223555272777577737523522223, by norm_num, by norm_num⟩

lemma OMA.A069837.w_38 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 38 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨23725552233555535775237223352322257753, OMA.A069837.p_23725552233555535775237223352322257753, by norm_num, by norm_num⟩

lemma OMA.A069837.w_39 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 39 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨555557752553752333333552235557573553357, OMA.A069837.p_555557752553752333333552235557573553357, by norm_num, by norm_num⟩

lemma OMA.A069837.w_40 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 40 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨7525272277235333325753533772277337573537, OMA.A069837.p_7525272277235333325753533772277337573537, by norm_num, by norm_num⟩

lemma OMA.A069837.w_41 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 41 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨55332777723325553757775225535237553777253, OMA.A069837.p_55332777723325553757775225535237553777253, by norm_num, by norm_num⟩

lemma OMA.A069837.w_42 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 42 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨325225232257553357733733553373333353755223, OMA.A069837.p_325225232257553357733733553373333353755223, by norm_num, by norm_num⟩

lemma OMA.A069837.w_43 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 43 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨7352223752525555777335752572753225553252353, OMA.A069837.p_7352223752525555777335752572753225553252353, by norm_num, by norm_num⟩

lemma OMA.A069837.w_44 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 44 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨27775725237335357752575253737755337253577527, OMA.A069837.p_27775725237335357752575253737755337253577527, by norm_num, by norm_num⟩

lemma OMA.A069837.w_45 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 45 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨535353557575227722735337722257227222337322777, OMA.A069837.p_535353557575227722735337722257227222337322777, by norm_num, by norm_num⟩

lemma OMA.A069837.w_46 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 46 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨7352733272253722723553727725532723555572233333, OMA.A069837.p_7352733272253722723553727725532723555572233333, by norm_num, by norm_num⟩

lemma OMA.A069837.w_47 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 47 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨53753272232275773357573255752737575225733253723, OMA.A069837.p_53753272232275773357573255752737575225733253723, by norm_num, by norm_num⟩

lemma OMA.A069837.w_48 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 48 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨237235527775335737533375227325353377525377533523, OMA.A069837.p_237235527775335737533375227325353377525377533523, by norm_num, by norm_num⟩

lemma OMA.A069837.w_49 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 49 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨7772532222572235553525333237275725277322232322727, OMA.A069837.p_7772532222572235553525333237275725277322232322727, by norm_num, by norm_num⟩

lemma OMA.A069837.w_50 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 50 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨32233227222233353723273332323357357535372573752257, OMA.A069837.p_32233227222233353723273332323357357535372573752257, by norm_num, by norm_num⟩

lemma OMA.A069837.w_51 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 51 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨572733253233233552732272553532232355333552772772577, OMA.A069837.p_572733253233233552732272553532232355333552772772577, by norm_num, by norm_num⟩

lemma OMA.A069837.w_52 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 52 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨3325277255533727777373737572277775735775727777533753, OMA.A069837.p_3325277255533727777373737572277775735775727777533753, by norm_num, by norm_num⟩

lemma OMA.A069837.w_53 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 53 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨23527722333373773727272272255375722275355537255553357, OMA.A069837.p_23527722333373773727272272255375722275355537255553357, by norm_num, by norm_num⟩

lemma OMA.A069837.w_54 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 54 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨353732533225327537233575353225573257572737272233332253, OMA.A069837.p_353732533225327537233575353225573257572737272233332253, by norm_num, by norm_num⟩

lemma OMA.A069837.w_55 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 55 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨7722557737355523553227753237737377537527527372753732257, OMA.A069837.p_7722557737355523553227753237737377537527527372753732257, by norm_num, by norm_num⟩

lemma OMA.A069837.w_56 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 56 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨22555355252275573775575727572327755732535732755327323737, OMA.A069837.p_22555355252275573775575727572327755732535732755327323737, by norm_num, by norm_num⟩

lemma OMA.A069837.w_57 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 57 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨725253273757277755353522555533577737373223555773335277727, OMA.A069837.p_725253273757277755353522555533577737373223555773335277727, by norm_num, by norm_num⟩

lemma OMA.A069837.w_58 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 58 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨5252335337773227755337535533323727572375235737233735577357, OMA.A069837.p_5252335337773227755337535533323727572375235737233735577357, by norm_num, by norm_num⟩

lemma OMA.A069837.w_59 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 59 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨23232573737755253223727255235222253322753735532333257353553, OMA.A069837.p_23232573737755253223727255235222253322753735532333257353553, by norm_num, by norm_num⟩

lemma OMA.A069837.w_60 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 60 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨373572725373232275732273235355722337773227322572737353335227, OMA.A069837.p_373572725373232275732273235355722337773227322572737353335227, by norm_num, by norm_num⟩

lemma OMA.A069837.w_61 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 61 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨5275357332537773322752325222737732527737337225523575352523533, OMA.A069837.p_5275357332537773322752325222737732527737337225523575352523533, by norm_num, by norm_num⟩

lemma OMA.A069837.w_62 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 62 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨35232232533257357223235773373372527335322725272522332275373277, OMA.A069837.p_35232232533257357223235773373372527335322725272522332275373277, by norm_num, by norm_num⟩

lemma OMA.A069837.w_63 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 63 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨755352552577272355757322555532277337732273772733733233233755353, OMA.A069837.p_755352552577272355757322555532277337732273772733733233233755353, by norm_num, by norm_num⟩

lemma OMA.A069837.w_64 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 64 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨7727757573277775233323353575323753277322252372573757273375522233, OMA.A069837.p_7727757573277775233323353575323753277322252372573757273375522233, by norm_num, by norm_num⟩

lemma OMA.A069837.w_65 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 65 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨52357225753553237223257357253725527335377535733373575522227733553, OMA.A069837.p_52357225753553237223257357253725527335377535733373575522227733553, by norm_num, by norm_num⟩

lemma OMA.A069837.w_66 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 66 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨232573323527375323522557777273337755352355572735237322355552523273, OMA.A069837.p_232573323527375323522557777273337755352355572735237322355552523273, by norm_num, by norm_num⟩

lemma OMA.A069837.w_67 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 67 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨2755375527557525733227773753355373273525255777553355537737577355577, OMA.A069837.p_2755375527557525733227773753355373273525255777553355537737577355577, by norm_num, by norm_num⟩

lemma OMA.A069837.w_68 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 68 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨35523755525532535755227557527775377575535737537277572353233275523523, OMA.A069837.p_35523755525532535755227557527775377575535737537277572353233275523523, by norm_num, by norm_num⟩

lemma OMA.A069837.w_69 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 69 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨357257775225237273552773227252335232773373522775535377255537333222327, OMA.A069837.p_357257775225237273552773227252335232773373522775535377255537333222327, by norm_num, by norm_num⟩

lemma OMA.A069837.w_70 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 70 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨5732233272777325533377522573552337352232327325373727232225732372332357, OMA.A069837.p_5732233272777325533377522573552337352232327325373727232225732372332357, by norm_num, by norm_num⟩

lemma OMA.A069837.w_71 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 71 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨77233577322572732375325335772555577252725735233333535557235732552575327, OMA.A069837.p_77233577322572732375325335772555577252725735233333535557235732552575327, by norm_num, by norm_num⟩

lemma OMA.A069837.w_72 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 72 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨723235757237727727572525525572323272335257532575753577533332257575275773, OMA.A069837.p_723235757237727727572525525572323272335257532575753577533332257575275773, by norm_num, by norm_num⟩

lemma OMA.A069837.w_73 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 73 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨5373553723735755727527225277332527255733572752557727332272523353357227733, OMA.A069837.p_5373553723735755727527225277332527255733572752557727332272523353357227733, by norm_num, by norm_num⟩

lemma OMA.A069837.w_74 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 74 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨37275225727533322523373323335225225353737723222255522722535777773555557733, OMA.A069837.p_37275225727533322523373323335225225353737723222255522722535777773555557733, by norm_num, by norm_num⟩

lemma OMA.A069837.w_75 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 75 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨233322252333522332757323372275322272552535373552522253333337723257732575533, OMA.A069837.p_233322252333522332757323372275322272552535373552522253333337723257732575533, by norm_num, by norm_num⟩

lemma OMA.A069837.w_76 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 76 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨3532272732737272377555727535723725327773755535323527232257732555332335777557, OMA.A069837.p_3532272732737272377555727535723725327773755535323527232257732555332335777557, by norm_num, by norm_num⟩

lemma OMA.A069837.w_77 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 77 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨53375375527777352257723735232553273357372252372753753237332725232523535273733, OMA.A069837.p_53375375527777352257723735232553273357372252372753753237332725232523535273733, by norm_num, by norm_num⟩

lemma OMA.A069837.w_78 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 78 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨527553532232555557552777325735552257723335273375232772755253235322532323222333, OMA.A069837.p_527553532232555557552777325735552257723335273375232772755253235322532323222333, by norm_num, by norm_num⟩

lemma OMA.A069837.w_79 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 79 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨5373223325373377237777725335727527727353373372222337755553575537555772552537237, OMA.A069837.p_5373223325373377237777725335727527727353373372222337755553575537555772552537237, by norm_num, by norm_num⟩

lemma OMA.A069837.w_80 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 80 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨33737732335557233377772533777325272552355535255355352325723253355575772577577327, OMA.A069837.p_33737732335557233377772533777325272552355535255355352325723253355575772577577327, by norm_num, by norm_num⟩

lemma OMA.A069837.w_81 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 81 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨532753272352572575772723232535753275727577337332752553577227525555357372522257233, OMA.A069837.p_532753272352572575772723232535753275727577337332752553577227525555357372522257233, by norm_num, by norm_num⟩

lemma OMA.A069837.w_82 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 82 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨3272537723323537757555557523723225237322775757523725322373725773227337573327327777, OMA.A069837.p_3272537723323537757555557523723225237322775757523725322373725773227337573327327777, by norm_num, by norm_num⟩

lemma OMA.A069837.w_83 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 83 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨27732227337377772375725555555733255575322735335227237737553727577377735532235252357, OMA.A069837.p_27732227337377772375725555555733255575322735335227237737553727577377735532235252357, by norm_num, by norm_num⟩

lemma OMA.A069837.w_84 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 84 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨572527722333757537727572537352522757253732235357753575355253352375375522223377552723, OMA.A069837.p_572527722333757537727572537352522757253732235357753575355253352375375522223377552723, by norm_num, by norm_num⟩

lemma OMA.A069837.w_85 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 85 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨7723252572375357272235532773235232257227227235732772555325773732357335522777735377257, OMA.A069837.p_7723252572375357272235532773235232257227227235732772555325773732357335522777735377257, by norm_num, by norm_num⟩

lemma OMA.A069837.w_86 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 86 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨27353732325235737235353777535777535222557777373332272755253523237257725733277753273253, OMA.A069837.p_27353732325235737235353777535777535222557777373332272755253523237257725733277753273253, by norm_num, by norm_num⟩

lemma OMA.A069837.w_87 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 87 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨752232535755222352333735222573222725335723255272232257373357322733225533733552773335323, OMA.A069837.p_752232535755222352333735222573222725335723255272232257373357322733225533733552773335323, by norm_num, by norm_num⟩

lemma OMA.A069837.w_88 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 88 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨2732232232337237755332732533772235237575735522322373333725772527325232537322335725725753, OMA.A069837.p_2732232232337237755332732533772235237575735522322373333725772527325232537322335725725753, by norm_num, by norm_num⟩

lemma OMA.A069837.w_89 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 89 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨57253723553723727353252522277375252725737733357752773373723522572232337275373723232272527, OMA.A069837.p_57253723553723727353252522277375252725737733357752773373723522572232337275373723232272527, by norm_num, by norm_num⟩

lemma OMA.A069837.w_90 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 90 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨527233327272577222773752252737377573327725735725225357572255235253537737732577275537277723, OMA.A069837.p_527233327272577222773752252737377573327725735725225357572255235253537737732577275537277723, by norm_num, by norm_num⟩

lemma OMA.A069837.w_91 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 91 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨2753335235572353357777233377752273223552232527733772727572252523572577733773752737572257377, OMA.A069837.p_2753335235572353357777233377752273223552232527733772727572252523572577733773752737572257377, by norm_num, by norm_num⟩

lemma OMA.A069837.w_92 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 92 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨25755737275325357255232353573323575325227323377353523777322723537322527733532377222555733553, OMA.A069837.p_25755737275325357255232353573323575325227323377353523777322723537322527733532377222555733553, by norm_num, by norm_num⟩

lemma OMA.A069837.w_93 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 93 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨337237353573322337233773223377522352233725533725753273255323355232273235577233325372257235757, OMA.A069837.p_337237353573322337233773223377522352233725533725753273255323355232273235577233325372257235757, by norm_num, by norm_num⟩

lemma OMA.A069837.w_94 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 94 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨7555757557735272235777732222327777277233233225275375737527755235523327327372323337773757737233, OMA.A069837.p_7555757557735272235777732222327777277233233225275375737527755235523327327372323337773757737233, by norm_num, by norm_num⟩

lemma OMA.A069837.w_95 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 95 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨27275737257333533553532372735323233353552353775352553377527222552532377725575232327572277523333, OMA.A069837.p_27275737257333533553532372735323233353552353775352553377527222552532377725575232327572277523333, by norm_num, by norm_num⟩

lemma OMA.A069837.w_96 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 96 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨723327327237555257237322755777552555273273272252333322553527755225577725372735235553777353722237, OMA.A069837.p_723327327237555257237322755777552555273273272252333322553527755225577725372735235553777353722237, by norm_num, by norm_num⟩

lemma OMA.A069837.w_97 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 97 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨3373552272725755572552573252775323375322555275537575353555373323253727537737777523775337277555773, OMA.A069837.p_3373552272725755572552573252775323375322555275537575353555373323253727537737777523775337277555773, by norm_num, by norm_num⟩

lemma OMA.A069837.w_98 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 98 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨35522573523722275553355735223275322353575523727233772723737753557752553575257327232552535572352357, OMA.A069837.p_35522573523722275553355735223275322353575523727233772723737753557752553575257327232552535572352357, by norm_num, by norm_num⟩

lemma OMA.A069837.w_99 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 99 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨522253777353553737222735253323222753727335577555252525233332333755533535732552223327753333552733533, OMA.A069837.p_522253777353553737222735253323222753727335577555252525233332333755533535732552223327753333552733533, by norm_num, by norm_num⟩

lemma OMA.A069837.w_100 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 100 ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 :=
  ⟨5523335225352273577225777275235353753237375555755327225255227575572535522732525533523222352557253253, OMA.A069837.p_5523335225352273577225777275235353753237375555755327225255227575572535522732525533523222352557253253, by norm_num, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a069837_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact OMA.A069837.w_1
  · exact OMA.A069837.w_2
  · exact OMA.A069837.w_3
  · exact OMA.A069837.w_4
  · exact OMA.A069837.w_5
  · exact OMA.A069837.w_6
  · exact OMA.A069837.w_7
  · exact OMA.A069837.w_8
  · exact OMA.A069837.w_9
  · exact OMA.A069837.w_10
  · exact OMA.A069837.w_11
  · exact OMA.A069837.w_12
  · exact OMA.A069837.w_13
  · exact OMA.A069837.w_14
  · exact OMA.A069837.w_15
  · exact OMA.A069837.w_16
  · exact OMA.A069837.w_17
  · exact OMA.A069837.w_18
  · exact OMA.A069837.w_19
  · exact OMA.A069837.w_20
  · exact OMA.A069837.w_21
  · exact OMA.A069837.w_22
  · exact OMA.A069837.w_23
  · exact OMA.A069837.w_24
  · exact OMA.A069837.w_25
  · exact OMA.A069837.w_26
  · exact OMA.A069837.w_27
  · exact OMA.A069837.w_28
  · exact OMA.A069837.w_29
  · exact OMA.A069837.w_30
  · exact OMA.A069837.w_31
  · exact OMA.A069837.w_32
  · exact OMA.A069837.w_33
  · exact OMA.A069837.w_34
  · exact OMA.A069837.w_35
  · exact OMA.A069837.w_36
  · exact OMA.A069837.w_37
  · exact OMA.A069837.w_38
  · exact OMA.A069837.w_39
  · exact OMA.A069837.w_40
  · exact OMA.A069837.w_41
  · exact OMA.A069837.w_42
  · exact OMA.A069837.w_43
  · exact OMA.A069837.w_44
  · exact OMA.A069837.w_45
  · exact OMA.A069837.w_46
  · exact OMA.A069837.w_47
  · exact OMA.A069837.w_48
  · exact OMA.A069837.w_49
  · exact OMA.A069837.w_50
  · exact OMA.A069837.w_51
  · exact OMA.A069837.w_52
  · exact OMA.A069837.w_53
  · exact OMA.A069837.w_54
  · exact OMA.A069837.w_55
  · exact OMA.A069837.w_56
  · exact OMA.A069837.w_57
  · exact OMA.A069837.w_58
  · exact OMA.A069837.w_59
  · exact OMA.A069837.w_60
  · exact OMA.A069837.w_61
  · exact OMA.A069837.w_62
  · exact OMA.A069837.w_63
  · exact OMA.A069837.w_64
  · exact OMA.A069837.w_65
  · exact OMA.A069837.w_66
  · exact OMA.A069837.w_67
  · exact OMA.A069837.w_68
  · exact OMA.A069837.w_69
  · exact OMA.A069837.w_70
  · exact OMA.A069837.w_71
  · exact OMA.A069837.w_72
  · exact OMA.A069837.w_73
  · exact OMA.A069837.w_74
  · exact OMA.A069837.w_75
  · exact OMA.A069837.w_76
  · exact OMA.A069837.w_77
  · exact OMA.A069837.w_78
  · exact OMA.A069837.w_79
  · exact OMA.A069837.w_80
  · exact OMA.A069837.w_81
  · exact OMA.A069837.w_82
  · exact OMA.A069837.w_83
  · exact OMA.A069837.w_84
  · exact OMA.A069837.w_85
  · exact OMA.A069837.w_86
  · exact OMA.A069837.w_87
  · exact OMA.A069837.w_88
  · exact OMA.A069837.w_89
  · exact OMA.A069837.w_90
  · exact OMA.A069837.w_91
  · exact OMA.A069837.w_92
  · exact OMA.A069837.w_93
  · exact OMA.A069837.w_94
  · exact OMA.A069837.w_95
  · exact OMA.A069837.w_96
  · exact OMA.A069837.w_97
  · exact OMA.A069837.w_98
  · exact OMA.A069837.w_99
  · exact OMA.A069837.w_100
