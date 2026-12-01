# Ön kayıt — Faz 5 "M2½ sabit yenileme": C = 22/5 Lean sertifikası (results/faz5_const44/20261127-164331)

Yazılma zamanı: 2026-11-27 16:43 (+03), yeni parametrelerle (Sürüm 1.3) hiçbir Lean sertifikası, kutu listesi, a₁ parçası,
C bileşimi ya da Lean derlemesi üretilmeden ÖNCE. Yazan: experimenter. Bu dosya koşudan sonra değiştirilmez.
(Önceden bilinen ve bu kaydın dayandığı sayılar yalnız şunlardır: results/4d_C_A6sharp/20261127-153308/metrics.json →
`result.C_rational_upper` = 2174143521563/500000000000 ≈ 4.348287043126 (tam hassasiyet), `A6sharp_extra.scenarios.
composite_coarse_lemma."A6sharp@new_selected".C_rational_upper` = 870261034683/200000000000 ≈ 4.351305173415 ("tümü kaba"),
`lemma_U.A6sharp.a0_natural` üst ucu 7.429354747309; results/faz5_step2b/20261127-001110 C bütçesinde dC/da₀ ≈ 0.35.)

## 1. Bağlayıcı tanımlar
- Sabit: definitions.md Sürüm 1.3, C_A = 22/5, k = 3, X₀ = 4·10¹⁸; b = 207/50, λ = 667/1250, κ = 3773/10000, N_* = 64670000000000.
- a₀: Lemma U♮ (code/notes/lemmas_4c_part4.md §4, kutulu formül a₀♮); a₁: Lemma U (Rev. 1) (değişmez formül, yeni κ).
- Değişmeyen sertifikalar (yeniden doğrulanır, bayt karşılaştırması kaydedilir): n₀^{D1} = 372453/500000, n₀^ζ = 3091053/500000
  (BoxN0.lean; κ'dan bağımsız), Euler çarpımları P = 10⁴ (Primes10k, EulerProducts), z₀ ≤ 77/4, 𝒥₁(0) ≤ 1029/1000 + 1017/1000·c_{L11}
  (Quadrature.lean), F1(207/50), F3 = 1/m_b (Prototype.lean).
- Üreteçler: code/numerics/lean_certs/{gen_all,gen_sharp,check_sharp,gen_estar_2c,params}.py ve code/numerics/cert_box_2b.py,
  `--params 1.3`. Aynı üreteçler `--params 1.1` ile Sürüm 1.1 dosyalarını bayt-aynı yeniden üretmelidir (regresyon kontrolü;
  geliştirmede yapıldı, bu koşuda kayıt için tekrarlanır).

## 2. Lean kayıp bütçesi (22/5 − 4.351305173415 ≈ 0.048695; "tümü kaba" referansına göre) — dağıtım
| Kalem | Lean'deki biçim | Pay (üst sınır) |
|---|---|---|
| a₀♮ | A0 = 186/25 = 7.44 (kutu/dal-sınır sertifikası, BoxLemmaU yöntemi) | ΔC ≤ 0.010 |
| a₁ | parçalı teğet sertifikası (gen_sharp a1_pieces, δ = 10⁻⁹) | ΔC ≤ 0.002 |
| z₀, 𝒥₁(0) | adım 2b kapalı biçim üst sınırları (değişmez) | ΔC ≤ 0.010 |
| c_Λ ≤ 16, c_e ≤ 1, c_Θ, Euler P = 10⁴ majorantları, C₂⁻ | adım 2a (değişmez) | ΔC ≤ 0.020 |
| Rasyonel yuvarlama (Enc, 18 anlamlı basamak; bileşim 13 ondalık) | | ΔC ≤ 0.001 |
Toplam pay ≤ 0.043 < 0.0487. Kalemler check_sharp.py'nin "kaba → Lean" tek tek geçiş tablosuyla ve cert_box_2b C bütçesiyle ölçülür
(tablo toplamsal değildir; yalnız tek tek etkiler). Ölçülen bir kalem payını aşarsa bu raporlanır; C ≤ 22/5 tutuyorsa koşu geçerli
sayılır (pay tablosu bir tahmindir, geçerlilik ölçütü değildir).

## 3. Sabit seçimleri (önceden)
- A0 = 186/25 = 7.44. Gerekçe: a₀♮ ≤ 7.429355 + ~0.0107 kutu payı; dC/da₀ ≈ 0.35 ile ΔC ≈ 0.004. Kutu sertifikası 7.44 ile
  bulunamazsa sırayla 7.45, 7.5 denenir ve kaydedilir.
- (E*): L₀ = 30, c^lo = ⌊c⌋₂ − 1/100 (adım 2b kuralı); elle verilen formlar M₆, M₇: c^lo = −6/5 (λ'ya bağlı, değişmez);
  M₁₀: c^lo = −195/100 (= 2·log κ'nın alt sınırının altında; Sürüm 1.1'de −153/100).
- 46 monomun yapısı adım 2b ile aynı olmalı (üreteç kontrol eder); her monomda A7 koşulu kesin kesirle.

## 4. Lean işi ve başarı ölçütleri
- Yeni modül `Goldbach.Analytic.LemmaEK`: Lemma E (∫₀^∞ e^{−σt}/(t+e) dt ≤ log(1 + 1/(σe)), σ > 0; Tonelli ile, notun §1 adımları)
  ve Lemma K (k(t)·log(1 + (1+c̄/t)/e) (0,∞)'da kesin artan, c̄ > 0; w log w − 2w + 2(1+1/e) ≥ 0; e < 1 + √3).
- Yeniden üretilen: BoxLemmaU (a₀♮), BoxEstar, SharpDefs, SharpBounds, LemmaUa1, Compose, EstarForms, EstarMono (Primes10k,
  EulerProducts bayt-aynı beklenir; değilse rapor). Elle: TheoremA.lean (C_A := 22/5; Sürüm 1.1 lemmaları silinmez, `C_A_v11`'e
  bağlanıp "Sürüm 1.1 (geçersiz, Sürüm 1.3)" notu alır), Close2cBasic (a0_le), Close2c/Close2d/Chebyshev (22/5, belge).
- Başarı: kök `lake build` exit 0, `error` satırı yok, `sorry` uyarısı yok; kütüphane kaynaklarında (yorumlar hariç)
  sorry/admit/native_decide/axiom yok; yeni Axioms modülündeki her `#print axioms` yalnız [propext, Classical.choice, Quot.sound];
  `Goldbach.Cert.Sharp.C_le_C_A : C_formula … ≤ Goldbach.C_A` (C_A = 22/5) hipotezsiz; `propKstar_numeric_full`,
  `theoremA_of_propKstar`, `corollaryC_of_propKstar` yeni parametrelerle derlenir.
- Kaydedilecek: Lean'de kanıtlanan C üst sınırı (C_formula_bounds_le'nin rasyoneli), 22/5'e pay, bütçe tablosu, modül süreleri.
- Başarısızlık: herhangi biri tutmazsa koşu "başarısız" + neden; formül uyuşmazlığı görülürse durulur, tahmin yapılmaz.
- Süre sınırı: tek koşu ≤ 2 saat (betik iç sınırı 7000 s).
