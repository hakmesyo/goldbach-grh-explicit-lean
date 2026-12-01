# Ön kayıt — A6♮ (keskin A6) ile C sabiti (results/4d_C_A6sharp/20261127-153308)

Yazılma zamanı: 2026-11-27 15:33 (+03), **a₀♮'ın, C'nin ya da bu deneyin herhangi bir sayısının hiçbir değeri hesaplanmadan önce**
(duman testi dahil). Yazan: experimenter. Bu dosya koşudan sonra değiştirilmez.

**Bu koşu teorem sabitini DEĞİŞTİRMEZ.** Teorem A'nın sabiti definitions.md'deki değerdir. Bu koşunun C'si "A6 keskin sürüm;
teorem sabiti DEĞİL — kullanıcı kararı bekliyor" etiketiyle kaydedilir. Hiçbir yuvarlak aday "öneri" olarak seçilmez; yalnız pay ölçülür.

## 1. Formül kaynağı (bağlayıcı)

- a₀♮: `code/notes/lemmas_4c_part4.md` §4 Lemma U♮ kutusu (b_A♮, b_A^{ζ♮}, b_B♮, 𝔡_n, φ₀♮, a₀^{♮,curve}); a₁: Lemma U (Rev. 1)
  (değişmez). Lemma E, A6♮, Lemma K: aynı not §1–§3.
- Diğer her şey (K⁺_* = `sharp`, (E*) = `build_Q` + `check_Estar`, C kutusu, F1–F3, η_*, N_*-terimi, n₀ yeniden doğrulama,
  sabitler, kareleme) 4d ile birebir: `results/4d_C/20261126-221304/prereg.md` §1–§2. Tek fark: `C_4d.lemma_U` yerine Lemma U♮.
- Uygulama: `code/numerics/C_4d_A6sharp.py`, `C_4d.py`'yi DEĞİŞTİRMEDEN içe aktarır, yalnız `lemma_U` adını çalışma anında yeni
  fonksiyona bağlar ve `C_4d.main()`'i aynen çağırır (aynı ızgara, aynı aşamalar, aynı seçim kodu). Kesit maksimumu aynı titiz
  `sup_cf` dal-sınır yordamıyla, iki dal (ζ, D1) ve pozitif kısım ile, tolerans 10⁻¹² (4d ile aynı) hesaplanır.

## 2. Arama uzayı ve seçim kuralı (4d ile AYNI)

4d ön kaydı §3 (Aşama 1: λ 19 değer, κ 27 değer, N_* 12 değer, 6156 nokta; b(λ) ayrık ℬ = {1 + j/100 : j = 1..900} üzerinde
F1·F3'ü en küçükleyen; Aşama 2: çarpanlar 2^{i/8}, 10^{i/4}, r₄/r₂; Aşama 3: 2^{i/32}, 10^{i/16}, r₄; i = −4..4; (C1)–(C5), (C7))
ve §4 (tüm uygun noktalar C üst sınırına göre artan; (C6) = (E*) bu sırayla; hepsini sağlayan ilk nokta; C üst ucun 12 ondalığa
yukarı yuvarlanmış rasyoneli). Izgara sınırına düşen optimum raporlanır; ızgara genişletilmez.

## 3. Ek ölçümler (aynı koşuda, seçimden sonra)

(a) **Eski parametrelerde A6♮:** b = 207/50, λ = 667/1250, κ = 937/2000, N_* = 64670000000000 (4d seçimi) noktasında, tam
hassasiyet (P = 10⁸, M = 10⁸, n = 200000, n₀ toleransı 10⁻⁶, Lemma U toleransı 10⁻¹²): a₀♮, K⁺_*, C, (C1)–(C7).
Ayrıca aynı noktada eski a₀ ile C yeniden hesaplanır ve 4d'nin 25610976263/5000000000 değeriyle karşılaştırılır (tutarlılık).

(b) **Lean-uyumlu bileşik senaryolar** (`results/4d_C_lean/20261126-231232/prereg.md` §4 ile aynı ayarlar; C_lean_sensitivity.py'nin
`build_K` ve `n0_tol` fonksiyonları değiştirilmeden çağrılır):
- "tümü kaba": P = 10⁴, M = 10⁴ (c_Λ lemma yolu), n = 1000, τ = 10⁻³ (n₀ ve Lemma U♮ toleransı);
- "tümü kaba (Chebyshev)": aynı, c_Λ Chebyshev+Abel yolu;
- "orta": P = 10⁵, M = 10⁵ (lemma yolu), n = 5000, τ = 10⁻⁴;
- "orta (Chebyshev)": aynı, Chebyshev yolu.
Her senaryo iki parametre noktasında: (i) bu koşunun A6♮ seçimi, (ii) eski 4d parametreleri. Parametre araması senaryolarda
YAPILMAZ. Her birinde: C aralığı ve rasyonel üst ucu, a₁, a₀♮, K⁺_*, (C1)–(C7) ((E*) yeniden kontrol, C5 n₀ kapsaması).

(c) **Seçilen noktada rapor:** a₁, a₀♮, eski formülle a₀ (aynı nokta), a₀♮'ın etkin girdisi (kesit / eğri) ve etkin dalı (ζ / D1),
φ₀♮'ın yaklaşık argmax'ı (float ızgara, 10⁵ nokta; yalnız tanı), eğri girdisi; K⁺_* ve 4d'deki alt-terim pay raporları
(C_4d.main içindeki 4d-10, 4d-15 blokları aynen); (E*) ve en küçük kabul edilebilir L_*.

(d) **Yuvarlak eşik payları (yalnız ölçüm, seçim/öneri YOK):** her senaryo ve nokta için C_üst ≤ e mi (arb üst ucuyla kesin) ve
pay e − C_üst, e ∈ {3.7, 3.75, 3.8, 3.9, 4.0, 4.5, 5.1222}; yalnız (C1)–(C7) tutuyorsa "geçerli".

## 4. Başarısızlık kuralları

- Seçimde (C1)–(C7)'yi sağlayan nokta yoksa koşu "başarısız" yazılır.
- 3(a)'daki eski-a₀ yeniden hesabı 4d'nin rasyonel üst ucunu üretmezse tutarlılık "başarısız" işaretlenir ve A6♮ sayıları yorumlanmaz.
- Herhangi bir noktada a₀♮ > a₀ (eski) çıkarsa raporlanır (not §4 Remark (2): b_B♮ ≥ 0 iken olmaz; olursa hata olarak incelenir).

## 5. Duman testi

Tam koşudan önce `results/4d_C_A6sharp_smoke/<damga>/` altına `--smoke` (4d duman alt ızgarası: λ, κ ∈ {1/2, 1}, N_* = 10¹²; ek
ölçümler küçük ayarlarla: tam hassasiyet yerine P = M = 10⁴, n = 1000, τ = 10⁻³). Sonuçları raporda KULLANILMAZ.

## 6. Süre

4d tam koşu 134 s sürdü; bu koşu ≤ 2 saat sınırındadır. İlerleme `results/_progress/4d_C_A6sharp.txt`.
