# ÖN KAYIT — faz5_M8a: önbelleksiz, sıralı TEMİZ derleme (yazıldı: `date` 2026-11-29 20:38:35'ten sonra, kayıttan ve her derleme işinden önce)

Görev: Faz 5, M8a (<internal>). leanchecker bu turun işi DEĞİL (M8b). Lean kaynağı DEĞİŞTİRİLMEZ; bu bir doğrulama turudur.
Karşılaştırma tabanı: `results/faz5_M8pre/20261129-201936/` (M8pre ikinci kayıt; `metrics.json` yeniden hesap sürümü).

## 1. Ön adım (kaydın parçası, kayıt betiği yapar)
1. Kayıt başında `env.txt`'ye: `date`, Lean/Lake sürümü, manifest, Python; `prereg.md` ve (varsa) `prereg_addendum.md` sha256'sı;
   kaynak ağacının sha256 listesi (code/lean/Goldbach.lean, code/lean/Goldbach/**/*.lean, lakefile.toml, lake-manifest.json,
   lean-toolchain, bu turun betikleri `code/scripts/faz5_M8a_*.sh`, `code/scripts/m8a_*.py`, ve kullanılan eski betikler
   `m8pre_decl_dump.lean`, `m8pre_final_check.lean`, `m8pre_util.py`, `extract_print_axioms.py`, `faz5_M6a_manifest.py`).
2. Goldbach'ın kendi derleme artıkları = `code/lean/.lake/build` (sembolik bağ hedefi
   `<data>/cache/lean/.lake/build`; yalnız `lib/lean/Goldbach*` ve `ir/Goldbach*` içerir) bütünüyle
   `<data>/results_big/faz5_M8a/<STAMP>/old_build/` altına TAŞINIR (silinmez). Taşımadan önce dosya sayısı,
   toplam boyut ve dosya listesinin sha256'sı kayda yazılır (`moved_build.txt`). `.lake/packages/**` (Mathlib ve diğer bağımlılıklar,
   Mathlib önbelleği) ve `~/.cache/mathlib` DOKUNULMAZ.
3. Taşımadan sonra `.lake/build` yokluğu kayda yazılır. Bir zaman işareti dosyası (marker) oluşturulur; derleme sonunda
   `.lake/packages` altında marker'dan yeni dosya sayılır.

## 2. Derleme (sıralı, tek seferde tek lake süreci)
- Modül kümesi S: `code/lean/Goldbach.lean`'in `Goldbach.*` içe aktarma kapanışı (kökün `lake build` ile derlediği modüller) + kök
  `Goldbach`. Kapanış dışında kalan `Goldbach/**/*.lean` dosyaları (ör. Pilot, SmallCheck kapanışta değilse) listelenir; kütüphanenin
  parçası olmadıkları için derlenmez (bilgi).
- Sıra: `m8a_util.py topo` ile hesaplanır ve `build_order.txt`'ye yazılır: önce Axioms olmayan modüller topolojik sırada (Kahn,
  eşitlikte ada göre), sonra son bileşeni `Axioms` içeren modüller topolojik sırada, `Goldbach.Analytic.M7eAxioms` en sonda (topolojik
  olarak mümkünse), sonra kök. Axioms olmayan bir modül bir Axioms modülünü içe aktarıyorsa topoloji önceliklidir ve bu not edilir.
- Her modül için ayrı çağrı: `lake -v --no-cache build <Modül>` (cwd code/lean); en sonda `lake -v --no-cache build` (kök hedef).
  Tek lake çağrısıyla kökün tamamı derlenmez. Ham çıktının tamamı `results_big/.../build_log_full.txt`'ye (sha256 `big_files.txt`'de);
  `results/` altına süzülmüş `build_log.txt` (durum satırları, `==` işaretleri, hata/uyarı-özet, `#print axioms` ve meta satırları).
- Zaman: kayıt başından itibaren derleme aşaması için üst sınır 6300 s; aşılırsa koşu durur, "başarısız (zaman sınırı)" yazılır ve
  kalan modüller yeni koşuda sürdürülür (açıkça raporlanır). Toplam koşu 2 saati aşamaz.
- İlerleme: `results/_progress/faz5_M8a.txt`, ≤ 30 s aralıkla; modül sayacı (i/|S|), yüzde, TAHMİN bitiş (gözlenen hız).

## 3. Derleme sonrası (aynı kayıt)
- Bildirim dökümü: `M8PRE_OUT=<run>/decl_dump.txt lake env lean ../scripts/m8pre_decl_dump.lean > <run>/decl_signatures.txt`.
- Final denetimi: `lake env lean ../scripts/m8pre_final_check.lean > <run>/final_check.txt`.
- `print_axioms.txt` (M7eAxioms çağrısı bölümü, `extract_print_axioms.py`), `hypcheck.txt` (aynı bölümden M8pre ile aynı grep
  deseni), `print_axioms_all.txt` (tüm logdaki benzersiz `#print axioms` girdileri).
- Yasak desen taraması: M8pre ile aynı `grep` komutu (`forbidden_scan.txt`) + `m8pre_util.strip_lean_comments` ile yorumsuz kodda
  tarama (kapanıştaki ve tüm Goldbach dosyalarında).
- Kayıt sonunda kaynak ağacı yeniden hash'lenir (`sources_sha256_end.txt`).

## 4. Başarı ölçütleri (hepsi true olmalı; `metrics.json` → `criteria`)
- (a) `clean_start`: derleme başlamadan `.lake/build` yok (taşındı), taşınan dosyaların listesi ve sha'sı kayıtlı.
- (b) `all_built`: S'deki HER modül (kök dahil) için tam bir "Built <Modül>" durum satırı var; her modülün logdaki İLK durum satırı
  "Built" (önceki bir "Replayed"/başka durum yok); S dışı Goldbach modülü için Built yok. (Bir modül bu koşuda derlendikten sonra
  sonraki çağrılarda "Replayed" görünmesi, bu koşunun kendi çıktısının yeniden oynatılmasıdır ve izinlidir; ölçüt ilk durum satırına
  bakar.) Ek bilgi: her çağrıda derlenen Goldbach modülleri (sıra doğruysa yalnız çağrılan modül).
- (c) `root_exit0`: kök `lake build` exit 0 ve bütün modül çağrıları exit 0.
- (d) `no_errors`: logda `error:` satırı 0; başarısız (`✖`) durum satırı 0.
- (e) `no_sorry`: logda `declaration uses 'sorry'` 0.
- (f) `forbidden_zero`: yorumsuz kodda yasak desen (sorry, admit, native_decide, axiom bildirimi, debug.skipKernelTC, implemented_by,
  extern, unsafe) 0 (kütüphane dosyalarında); ham grep çıktısı M8pre `forbidden_scan.txt` ile aynı (yalnız yorum satırları).
- (g) `axioms_same`: (g1) `print_axioms.txt` M8pre `print_axioms.txt` ile birebir aynı; (g2) `hypcheck.txt` M8pre `hypcheck.txt` ile
  birebir aynı (107 satır); (g3) tüm benzersiz `#print axioms` girdileri kümesi M8pre `build_log.txt`'deki küme ile aynı; (g4) her girdi
  {propext, Classical.choice, Quot.sound} alt kümesi; (g5) `final_check.txt` M8pre `final_check.txt` ile birebir aynı ve
  `final_theoremA`, `final_corollaryC` aksiyomları tam olarak [propext, Classical.choice, Quot.sound], FINALDEFEQ ok=true ×2.
- (h) `decl_dump_same` (<internal> T3): `decl_dump.txt` M8pre `decl_dump_after.txt` ile bayt bayt aynı (5493 satır);
  `decl_signatures.txt` M8pre `decl_signatures_after.txt` ile birebir aynı.
- (i) `sources_unchanged`: kayıt sonu kaynak ağacı hash'i başla aynı (yeni/silinmiş dosya yok); Lean kaynakları (code/lean/Goldbach.lean
  ve Goldbach/**/*.lean, lake dosyaları) M8pre `sources_sha256_end.txt` ile aynı; prereg sha kayıt sonunda `prereg_sha256.txt` ile aynı.
- (j) `packages_untouched`: derleme sonunda `.lake/packages` altında marker'dan yeni dosya 0 (Mathlib yeniden derlenmedi/yazılmadı).
- (k) `time_ok`: toplam koşu < 7200 s.
`all_success_criteria` = hepsinin VE'si. Herhangi biri false ise koşu "başarısız" sayılır ve nedeni yazılır; ölçüt ya da eşik kayıttan
sonra değiştirilmez. Betik hatası çıkarsa düzeltme `prereg_corrections.md`'ye yazılır, kayıt girdileri değiştirilmeden yeniden hesap
yapılır ve özgün metrics korunur.

## 5. Kuru deneme (kayıttan önce)
`m8a_util.py` analiz kısmı M8pre `build_log.txt` üzerinde kuru koşturulur (beklenen: (b) false — M8pre artımlıydı, Replayed var;
(g3) kendi kendisiyle aynı; ayrıştırıcı sayıları M8pre ile tutarlı: Built 27, Replayed 1140). Sonuçlar `dry/` altına.

## 6. Kurallar
Kayıt sırasında hiçbir kaynak dosyası yazılmaz. Eşzamanlı başka Lean/leanchecker süreci yok. Python yalnız
`<data>/venv/Scripts/python.exe -B betik.py`. Saatler `date` çıktısından. Seed: 0 (yalnız kayıt; belirlenimci).
