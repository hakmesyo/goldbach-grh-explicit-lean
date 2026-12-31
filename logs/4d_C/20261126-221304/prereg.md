# Ön kayıt — Faz 4d: Teorem A'nın C sabiti (results/4d_C/20261126-221304)

Yazılma zamanı: 2026-11-26 22:13 (+03), **C'nin, K⁺_*'ın, a₁'in ya da herhangi bir ♯-niceliğin hiçbir değeri
hesaplanmadan önce** (duman testi dahil). Yazan: <internal>. Bu dosya koşudan sonra değiştirilmez.

## 1. Formül kaynağı (bağlayıcı)

- C kutusu: `code/notes/lemmas_4c_part3.md` §9.2 (Revision 2); K⁺_*: Önerme K̄* (§9.1 tablosu, Rev. 2 satırları);
  a₁, a₀: Lemma U (Rev. 1) kutusu (§5R); σ_S^♯: Lemma Σ (§6); 𝒥^♯, 𝒵₀^♯ (2R), ℛ^♯: Lemma A8 (§2);
  𝔞_{1,n}, 𝔷_{1,n}, c_A, c_Z: Lemma A6^sp (§4R.3); ε_{A1}^♯, 𝔥₁^♯, 𝔥_Q^♯: §3.4; değişmeyen satırlar
  (X_Z^♯, X_Θ^♯, J_Z^♯, J_H^♯, B₁^♯, B₂^♯, i₀): `lemmas_4c_part2.md` §5.1 / §9.1; (E*) açılım kuralı: §12.1 (Rev. 2),
  biçim listesi §12.3, monotonluk ölçütü Lemma A7′ (§12.2). n₀^{D1}, n₀^ζ: Lemma G′ (Rev. 1) (§4R.2).
- <internal> T-1 (4d-15(b)) doğru okuması uygulanır: K^{(ζ)}_* yalnız tanıdır, sınır değildir; n₀^ζ > n₀^{D1} iken
  K^{(ζ)}_* ≤ K⁺_* ve pay 1 − K^{(ζ)}_*/K⁺_* ≥ 0.

## 2. Sabit tutulanlar (arama dışı)

- X₀ = 4·10^18 (rasyonel, sabit).
- Varsayılanlar (§0.2): B–W varyantı (γ₁ YOK), g(q) ≤ √q, σ = +1, (G) bölünmüş, n₁ = 1/π, çapa y₀ = 1, t₀ = x^{3/2}.
- Asal kesimi P = 10^8 (c_8b, c_{1/2}, c_T, c_g, C₂⁻), c_Λ kısmi toplam M = 10^8, c_e kesimi M = 80, c_Θ: J = 8.
- n₀^{D1}: Lemma G′ (Rev. 1) parça 2, (q₁, t₁, x_*) = (10^13, 20, 1000); n₀^ζ: parça 3, t₁^ζ = 20.
  Bu koşuda yeniden hesaplanır (doğrulama); kullanılan değer, bulunan titiz üst sınırın 6 ondalığa yukarı yuvarlanmış
  rasyoneli. Önceki koşudaki değerle (372453/500000, 3091053/500000) karşılaştırılıp raporlanır.
- Sayısal sabitler (c_8b, c_{1/2}, c_T, c_g, c_Θ, c_e, c_Λ, c_L11, n₀) üst uçlarıyla (C₂⁻ alt rasyoneliyle) nokta olarak
  girer; tüm ♯-nicelikler bunlarda azalmayandır. Hesap arb (python-flint 0.9.0), 120 bit.
- 𝗓₀ = Z⁺_ζ(0) ve 𝒥₁(0): [0, T] üzerinde aralık-Riemann kapsaması (alt aralık başına integrand aralık değerlendirmesi)
  + kapalı kuyruk sınırı; T = 40, alt aralık sayısı 200000 (ayrıca 100000 ile tutarlılık raporu).

## 3. Arama uzayı

Arama değişkenleri: b, λ, κ, N_* (hepsi rasyonel). r₄(x): x'in 4 anlamlı basamağa yuvarlanmış ondalık rasyoneli;
r₂(x): 2 anlamlı basamak.

- **Aşama 1 (kaba ızgara):** λ ∈ {r₄(2^{j/2}) : j = −8,…,10} (19 değer), κ ∈ {r₄(2^{j/2}) : j = −16,…,10} (27 değer),
  N_* ∈ {10^k : k = 8,…,18} ∪ {4·10^18} (12 değer). 6156 nokta.
- **b seçimi (her λ için, ayrık):** b ∈ ℬ = {1 + j/100 : j = 1,…,900}. K⁺_* ve N_*-terimi b'ye bağlı değildir; b(λ) :=
  F1(b)·F3(b,λ) üst ucunu en küçükleyen b (eşitlikte küçük b).
- **Aşama 2 (rafine 1):** Aşama 1'in (C1)–(C5), (C7)'yi sağlayan en küçük-C noktası (λ₁, κ₁, N₁) çevresinde
  λ ∈ {r₄(λ₁·2^{i/8})}, κ ∈ {r₄(κ₁·2^{i/8})}, N_* ∈ {r₂(N₁·10^{i/4})} ∩ [10^8, 4·10^18], i = −4,…,4 (en çok 729 nokta).
- **Aşama 3 (rafine 2):** Aşama 2'nin en küçük-C noktası çevresinde λ, κ için çarpan 2^{i/32}, N_* için 10^{i/16}
  (N_* r₄ ile), i = −4,…,4, aynı kısıtlarla.

Her noktada: (C1) λ, κ > 0, b > 1; (C2) λN_* ≥ 4; (C3) κ√N_* ≥ 2, κ_- > 0; (C4) N_* ≥ e³ ve η_* < 1; (C5) n₁ = 1/π,
n₀^{D1}, n₀^ζ yukarıdaki gibi; (C7) X₀ ≥ N_* aralık aritmetiğiyle kontrol edilir; sağlamayan nokta "uygun değil"
diye kaydedilir. Her uygun nokta için C, kutudaki formülün titiz üst sınırıdır (arb üst ucu).

## 4. Seçim kuralı

"C'yi en küçükleyen (b, λ, κ, N_*) seçilir; arama ızgarası ve rafine adımları yukarıda önceden belirlenmiştir; her
nokta için C titiz üst sınırdır; seçilen noktanın C'si teoremin sabitidir."

Uygulama: üç aşamanın tüm uygun noktaları C üst sınırına göre artan sıralanır; (C6) = (E*) (Lemma A7′ ile, §12.1 Rev. 2
açılımı) bu sırayla kontrol edilir; (C1)–(C7)'nin hepsini sağlayan ilk nokta seçilir. Seçilen noktanın C'si, üst ucun
12 ondalığa yukarı yuvarlanmış rasyonelidir. Seçimin meşruluğu: her uygun nokta ayrı ve geçerli bir Teorem A verir;
en küçüğünün seçilmesi sonucun geçerliliğini etkilemez.

Izgara sınırına düşen bir optimum raporlanır; ızgara bu koşu içinde genişletilmez (genişletme yeni ön kayıt gerektirir).

## 5. Raporlanacaklar (seçilen nokta için)

a₁, a₀, ρ = a₁/(λ√κ/(2κ_-)), max φ₁'in c_A/c_B ayrışımı, φ₀ ve eğri girdisinde etkin dal (ζ / D1); Φ̄ sınırı
(eğri ve kesit girdileri); K⁺_* ve 𝔰^♯, 𝔦^♯, 𝔧^♯, 𝔟^♯ ile her alt mertebe teriminin payı (1 − K(terim silinmiş)/K⁺_*);
(E*): B₁–B₁₁, M₁–M₁₉ (s, c), pozitiflik, her 𝒬'nun monom listesi, A7′ (ve karşılaştırma için A7) altında en küçük kabul
edilebilir L_*; (C1)–(C7) evet/hayır + değer; η_*, m_b, F1–F3, C, N_*/(2X₀^{1/2}(log X₀)³); 4d-6 (Δ^ζ_K4(0; γ₁⁻),
γ₁⁻ = 14 yalnız tanı, γ₁ ≥ 14 projede birincil kaynaktan DOĞRULANMADI), 4d-10 ve 4d-15 pay raporları (a₀/L_*,
a₀ − a₀|_{n₀^ζ↦n₀^{D1}}, K^{(a₀)}_*, K^{(ζ)}_* ve C için aynı paylar); C ≤ 1.27·10^4 karşılaştırması (yalnız ölçülen
değer); C·X₀^{1/2}(log X₀)³ < X₀/2 kontrolü.

## 6. Duman testi

Tam koşudan önce küçük bir alt ızgarayla (λ ∈ {1/2, 1}, κ ∈ {1/2, 1}, N_* ∈ {10^12}) `results/4d_C_smoke/` altına duman
testi yapılır; sonuçları seçimde KULLANILMAZ.
