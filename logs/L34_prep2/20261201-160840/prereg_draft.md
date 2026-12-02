# L34 ön kayıt TASLAĞI (prereg_draft) — faz5_L34, C_A = 311/100, son temiz derleme + leanchecker + ölçümler

Durum: TASLAK. Yazan: experimenter (L34 hazırlık-2, results/L34_prep2/20261201-160840). Kesin `prereg.md`yi orchestrator yazar
ve L34 koşu klasörüne (results/faz5_L34/<damga>/) koyar; sha'sı `prereg_sha256.txt`ye yazılır. Betik (`faz5_L34_util.py prereg`)
koşu klasöründeki BÜTÜN `prereg*.md` dosyalarını kendi `*_sha256.txt` dosyalarıyla denetler (CR yok); biri tutmazsa faz çalışmaz
(erken çıkış, exit 4, FAILED.txt'ye satır EKLENİR).
Deterministik; seed=0 yalnız kaydedilir.

## 1. Dayanak (ön kayıt metinleri; çelişkide sonraki sürüm geçerli)

- state/definitions.md Sürüm 1.5 (4(c)–(e)), 1.5a, 1.5b (d′), 1.5c, 1.5d (L34 kesin biçim), 1.5e (f′ yöntem ayrıntısı; Pilot), 1.5f
  (critic 20261201-1700 ekleri). Bu taslak yazılırken definitions.md sha256: 9c3dec7b518ef1dbe1c9d40d91ddb6fc84f739a74b7f824293334918a67fad49.
- reviews/20261201-1600-critic.md (L34 brief), reviews/20261201-1700-critic.md (C1, C2, Soru 2–6, K1–K5; sha a015ac68…3f45).
- Hazırlık turları: results/L34_prep/20261201-150405 (T2, kuru sınama 4. deneme, claims #409); results/L34_prep_pilot/20261201-155845
  (Pilot 5/5, claims #410); results/L34_prep2/20261201-160840 (K5 yorum temizliği, 1.5f betik düzeltmeleri, yeni kuru sınama ve donma).
- Hazırlık-2 ekleri (bu klasörde): prereg_ek_K5.md (K5 değişiklikleri; (b) kümesi değişmez), prereg_ek_scripts.md (betik
  değişiklik planı ve S0 sha'ları).

## 2. Donmuş tabanlar (L34 sırasında değişirse kayıt geçersiz; her fazın başında ve sonunda ölçülür)

§2a (ölçülen, 2026-12-01 ~17:38; betikteki PREP = results/L34_prep2/20261201-160840):
- Kaynak donması (L34 tabanı): results/L34_prep2/20261201-160840/source_freeze_sha256.txt, 140 dosya, liste sha256
  73be1a1397bbce40109168b08db01ea9ad159c9ba269120eb16ab5855398d1ba. L34_prep donmasından (42ec76f9…) fark yalnız K5:
  Hypotheses.lean 4fa6e52d…96dc, Final.lean 33ece9cd…c0df6 (yalnız yorum; R′ eşit).
- Betik donması: results/L34_prep2/20261201-160840/scripts_freeze_sha256.txt, 14 dosya, liste sha256
  f56d6c2758e4901b066ad046b168a8839fc6423d9e2c0b65b418b620587a0fa7. İçinde:
  faz5_L34_run.sh 1472f53e5839f37cc93a8ce879f407e6001b51cad3adf9a6db8ec5b6a3b5e227;
  faz5_L34_util.py c724842ec2f283f9e29ec36cf968f9adc73e8a362464b3e7d239253c37610958;
  faz5_L34_check_body.lean e76b1042e14dd1e7282bf5cbcaa0ff335e4fe397e1068db51ab9601ee75ceb35;
  L34_prep_util.py 1c42a194…895f; faz5_iplus2_util.py 953aa0b0…aff; m8a_util.py 40aef77b…d21; m8b_root_replay.lean 79db4dd9…d21;
  cert_box_iplus.py ad4ee53a…36c; diğerleri listede.
- Donma sonrası doğrulama: attempt2/verify_src_prep2_after_freeze.json ve verify_scripts_prep2_after_freeze.json → equal true;
  (b) gerçek ağaçta donma dahil true (attempt2/bsrc_after_freeze.json).
- Not (critic 1700 Soru 3, sıra kuralı): betik değişikliğinden önce yazılan ek prereg_ek_scripts.md planı ve "önce" sha'larını
  içerir; "sonra" sha'ları (S0) değişiklikten SONRA ölçülüp eklendi (yeni sha değişiklikten önce bilinemezdi). Kuru sınamada
  uygulama düzeltmesi gerekmedi.

Sabit referanslar (betikte sabit; L34'te yeniden ölçülmez, yalnız okunur):
- Aşama 2 taban listesi results/faz5_iplus2/20261201-135324/base_sources_sha256.txt sha256 689633ced742063d3befabf5132b5a2acb5c0b4cc8f01dc929a4e1914333512c
- Aşama 2 bitiş listesi …/sources_sha256_end_B.txt sha256 05243fe4268b3f3fffe9e111a83eb48c31a4cbbb98b6b604462b072d714c9a86
- Aşama 2 taban denetim çıktısı …/baseline/check.out sha256 4594e557640b1a3dcc836b48f0b2c3200c0fee214585074faaca0b0ef82a52d0 (yalnız bilgi karşılaştırması)
- Mathlib .olean liste sha (claims #364): 4ff47481f84e7410951164f24507ff6dbfe7a3a183b6890b0210c454f80eb585 (ölçüt j)
- Compose (i+) blok sha (Aşama 2 üretici): d331fd85… (ölçüt h: blok sha = L34 check fazında yeniden koşan üretici çıktısı)
- v8.1 arşivi (yalnız okunur): frozen/lean_v8_1/lean_v8_1_src_20261130-172855.tar.gz sha256 3138abc78849aa5efa284ded17cd8848c1cdea0e782b89f36bae5ee64703a2e0

## 3. Koşu planı (sıralı; aynı anda tek Lean süreci; her faz ayrı çağrı, her biri ≤ RUN_LIMIT_S = 6900 s < 2 sa)

Komut (proje kökünden; <R> = results/faz5_L34/<damga>):
1. `bash code/scripts/faz5_L34_run.sh --run <R> --phase build --seed 0`  (Koşu 1: M8a protokolü; .lake/build taşınır, silinmez;
   her modül ayrı `lake -v --no-cache build <M>`, kapanış topolojik sırada, sonra kök, sonra kapanış dışı 5 Pilot modülü)
2. `bash code/scripts/faz5_L34_run.sh --run <R> --phase lc --seed 0`     (Koşu 2: leanchecker -v her modül + kök replay)
3. `bash code/scripts/faz5_L34_run.sh --run <R> --phase check --seed 0`  (Koşu 3a: üretici, denetim dosyası, negatif testler)
4. `bash code/scripts/faz5_L34_run.sh --run <R> --phase final --seed 0`  (Koşu 3b: metrics_<faz>.json, final --pre, verify, final)
Kanıt koruma (1.5f): bir faz aynı koşu klasöründe bir kez çalışır (`phase_started_<faz>.txt`); tekrar yeni damga ya da `<R>/attemptN/`
(tam yeni koşu klasörü). FAILED.txt yalnız ekleme kipinde yazılır. Erken çıkış: faz başında prereg/kaynak/betik denetimi tutmazsa faz
çalışmaz. Kaldığı yerden devam YOK (build bilinçli olarak sıfırdan; lc durursa `lc_resume_from.txt` yalnız bilgi).
Kayıt geçerli sayılır ancak ve ancak `<R>/metrics.json` → `all_criteria_true = true` (FAILED.txt yok).

## 4. Ölçütler (betikteki adlarla; hepsi true olmalı)

build: a0_prereg, a_clean_start, b_all_built_first_status_Built, c_closure_and_root_exit0, c_outside_closure_built (5 Pilot),
  d_no_errors, e_no_sorry (iki tırnak biçimi), j_packages_untouched (paket dizininde yeni dosya 0, Goldbach dışı Built 0, Mathlib liste
  sha = 4ff47481…), m_sources_frozen, m_scripts_frozen (build_start ve build_end).
lc: g_leanchecker_all (her modül exit 0, stderr 0, "replaying <M>"; kök "M8B_ROOT_OK Goldbach"; son satır kök), g_olean_unchanged
  (build_end = lc_start = lc_end), m_sources_frozen, m_scripts_frozen.
check: f_prime_expr_eqv (f′; §5), b_source_tree ((b); §6), e_named_axioms, e_main_theorems_axioms (⊆ {propext, Classical.choice,
  Quot.sound}), l_full_axiom_scan (bütün Goldbach.* ve Goldbach.Pilot.* sabitleri; standart dışı 0, axiomInfo 0, pilot > 0),
  d_prime (token taraması 0 + l + denetim dosyası exit 0, sorry 0, error 0), h_values (A0I = 326443/100000, R_new =
  776861545863/250000000000, current_equals_generated, blok sha dosya = üretici), j_prime_C_le_C_A (bağlayıcı 0, sağ taraf
  `Goldbach.C_A` sabiti, aksiyomlar standart, R ≤ 311/100), i_negative_tests (P, CA311 derlenir; N1 31/10, N2a 4·10^17, N2b
  BinaryGoldbachUpTo sınırı, CA310 derlenmez, hata bölgede), g_olean_unchanged (build_end = check_start = check_end),
  m_sources_frozen, m_scripts_frozen.
final: <faz>.present ve bütün faz ölçütleri, final.scripts_pre_and_post_metrics, final.sources_pre_and_post_metrics, final.prereg.
Yalnız bilgi (ölçüt değil): ham Expr.eqv; boşluk-normalleştirilmiş metin karşılaştırması; bellek tepe değeri; deprecated uyarı sayısı
(makalede "warning-free" denmez; critic 1700 K7); cache_state.txt.

## 5. f′ usulü (Sürüm 1.5d/1.5e/1.5f) ve usul cümlesi

Yöntem: her F_ENTRIES girdisinin taban metni Aşama 2 taban kaynağından MEKANİK alınır (aday kopyalar sırayla; seçilen metnin sha'sı
HER durumda Aşama 2 taban listesine eşit olmalı), literal `22 / 5` → `311 / 100` mekanik değiştirilir (taban literal sayıları
önceden sabit), yeni ortamda elaborate edilir; her ispat alt-terimi (`Meta.isProof`) kendi tipine uygulanmış sabit bir işaretle
değiştirildikten sonra `Expr.eqv`. Girdiler: 17 ifade/değer girdisi + Statement.lean ve Hypotheses.lean'deki BÜTÜN `def` gövdeleri
(ad-düzeyi karşılaştırma boşluğu; critic 1700 C2); iki dosyadaki `def` adlarının mekanik listesi betikteki listeyle aynı olmalı.
Bilinçli fark: yalnız C_A literal'i. Not: `Expr.eqv` bağlayıcı türünü (örtük/açık) ayırt etmeyebilir; anlamsal etkisi yok.

Usul cümlesi (aynen, 1.5f / critic 1700 Soru 3): "f′ eşitlik ilişkisi (ispat-ilgisizliği normalleştirmesi) gerçek karşılaştırma
görüldükten SONRA seçildi; ham `Expr.eqv` bilgi olarak raporlanır; ayırt ediciliği negatif varyantlarla (fazladan hipotez, başka
literal, bağlayıcı içi literal 5/7→5/8 ve 4·10^18→4·10^17) gösterildi. Bu yüzden L34'teki f′ = true bağımsız bir sınama sayılmaz;
kanıt değeri yöntemin sağlamlığından gelir. Makalede asıl dayanak StatementBridge'in kernel tarafından eşlenmesidir; f′ destekleyici
kayıttır."

## 6. (b) kaynak ağacı ölçütü (Sürüm 1.5f; K5 eki ile küme değişmez)

L34 kaynak ağacı = kaynak donması (iki yönlü) VE Aşama 2 taban listesine karşı: değişen küme TAM olarak şu 14 dosya, eklenen/silinen 0:
{TheoremA, Statement, Final, Elementary/Chebyshev, Cert/Compose, Cert/Close2cBasic, Analytic/LemmaUAnalytic, Basic, Cert/Close2c,
Cert/Close2d, Analytic/Montage, Cert/Const44Axioms, Hypotheses, Analytic/VarAssembly}.
Kurallar (R′ = R1–R5, dize sabitleri kod): Statement/Final/Chebyshev yalnız literal (taban sayısı 2/2/3); TheoremA/Compose: Aşama 2
bitiş kopyası (sha = end_B listesi) + mekanik _v13 adlandırma + yalnız `@[deprecated] alias` satırları (alias kümesi önceden sabit);
diğer 9 dosya R′ eşit (yalnız yorum). Hypotheses ve Final'daki K5 yorum değişiklikleri bu kuralları etkilemez (prereg_ek_K5.md).

## 7. Kuru sınama sonucu (bu hazırlık turunda; betikler kullanılmadan önce)

§7a: results/L34_prep2/20261201-160840/attempt2/dry_test.txt (sha fa0b5e5476956fae821c936f64c7aa9ac417bc3b25746320259820a24644ad7b),
dry_test.json (cd40b6fa…13): HEPSİ True, ilk denemede. Sürüm 1.5d dört madde + 1.5b dört d′ sınaması + ekler (j′ üç durum, başka
literal, d′(ii) temiz/axiom, negatif testler) + 1.5f ekleri: final sentetik (geçen koşu FAILED.txt bırakmaz; bozuk koşu eski satırı
korur, ekler), bağlayıcı-literal 3 varyant false, gövdesi değişmiş bağımlılık (ifade f′ true = ad-düzeyi boşluk; bağımlılık f′ false;
sentetik ağaçta (b) false), küme dışı yorum değişikliği (b) false, (b) gerçek ağaç true, Pilot axscan (5784 sabit, 103 Pilot,
standart dışı 0, axiomInfo 0), def listeleri mekanik eşit. Gerçek karşılaştırma f′ 37/37 (17 + Statement 11 + Hypotheses 9 `def`).
Not (critic 1700 K1): 1.5d (i) taban-taban maddesi neredeyse totolojik; asıl sınama "gerçek karşılaştırma" maddesidir.

## 8. Bilgi ölçümleri (L34 öncesi; ölçüt değil) — attempt2/info_K3_K4.json

- Mathlib .olean liste sha (gerçek veri): 8643 dosya, 4ff47481…b585 = claims #364 (eşit).
- Compose (i+) blok sha şimdiki dosyada d331fd85…e620 = Aşama 2 üretici (eşit; 65 satır).
- axscan sayıları: L34 taraması (Pilot dahil) 5784 − 103 Pilot = 5681 (L34_prep geliştirme taramasıyla aynı). Aşama 2 IP2_AUDIT
  denetim dosyasının kendi sabitlerini de sayar: Aşama 2 denetim dosyası şimdi yeniden koşturuldu → 5696 (kayıtta 5692). Türetilmiş:
  5696 − 5681 = 15 denetim dosyası sabiti; 5692 → 5696 farkı 4 = T2'deki 4 deprecated alias ile tutarlı. Makaleye bir sayı girecekse
  L34 check fazının `L34_AXSCAN` değeri (kapsam: Goldbach.* + Goldbach.Pilot.*, denetim dosyası hariç) kullanılmalı.

## 9. Orchestrator'a açık noktalar (taslak; karar orchestrator/kullanıcının)

- K5 kapsamı: yalnız Hypotheses.lean ve Final.lean temizlendi; Lean ağacında 114 dosyada 414 yorum satırı iç süreç atfı kalıyor
  (prereg_ek_K5.md §3; üretilmiş dosyalar ve (h) çapası nedeniyle). Temizlenecekse L34'ten ÖNCE ayrı tur + yeni donma gerekir.
- Kesin prereg.md bu taslaktan yazılırken §2a sha'ları ve §4 ölçüt adları aynen alınmalı; `prereg_sha256.txt` CR'siz dosyanın sha'sı.
