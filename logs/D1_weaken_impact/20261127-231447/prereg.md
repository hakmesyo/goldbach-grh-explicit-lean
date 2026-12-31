# Ön kayıt — D1_weaken_impact (hesaptan önce yazıldı, 2026-11-27)

Görev: <internal> kararı "tamam, önce etkisini ölç sonra karar verelim" (<internal>). Ölçüm; karar <internal>.
Varyantlar: V0 (D1_BMOR olduğu gibi), V1 (ℓ ≤ 1.567 ⇒ N = 0 kolu yok; N⁺ = max(0, P_q) her yerde),
V2 (V1 + |N − M_q| ≤ 𝓔 + 1/4, işaretten bağımsız).
Kurallar (önceden):
1. V0 regresyonu: n₀^{D1} rasyoneli = 372453/500000, n₀^ζ = 3091053/500000 ve tam C rasyonel üst ucu =
   2174143521563/500000000000 (results/4d_C_A6sharp/20261127-153308 result.C_rational_upper) BİREBİR. Tutmazsa sonuç
   kullanılmaz, durum "başarısız".
2. n₀^{D1}: C_4d.n0_split, aynı parametreler (q₁ = 10¹³, t₁ = 20, x* = 1000, t₁^ζ = 20, tol 1e-6), yalnız
   constants_4d_pre.Nq varyanta göre değiştirilir; kullanılan değer dec_up(sup, 6).
3. G_D1 (sertifika değeri 372453/500000 ile) sağlanır ⇔ sup 𝔯^{D1} aralığının üst ucu ≤ 372453/500000; pay = fark.
4. C: seçilen nokta (b, λ, κ, N_*) = (207/50, 667/1250, 3773/10000, 6.467·10¹³), Lemma U♮, P = M = 10⁸, tolU 1e-12;
   C ≤ 22/5 ⇔ arb üst uç ≤ 22/5 ve C1–C7 koşulları doğru. Pay = 22/5 − C rasyonel üst ucu.
5. Kaba (Lean) yol: n₀ girdileri Lean sertifikasındakiyle aynıysa Lean değeri değişmez (aynı formül, aynı rasyoneller);
   değilse kestirim = 4.353201093663 + (kaba C_Vk − kaba C_V0), P = M = 10⁴ cheb; "kestirim, Lean sonucu değil" etiketli.
Parametre seçimi yeniden YAPILMAZ (sabit nokta).
