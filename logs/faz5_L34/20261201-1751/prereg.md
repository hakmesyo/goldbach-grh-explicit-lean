# L34 KESİN ön kayıt (prereg.md) — faz5_L34, C_A = 311/100: son temiz derleme + leanchecker + ölçümler

Koşu klasörü: results/faz5_L34/20261201-1751. Yazıldı: 2026-12-01, experimenter (orchestrator görevi; definitions.md Sürüm 1.5g).
Koşu 1 (build) başlamadan ÖNCE yazıldı. sha256'sı prereg_sha256.txt'de (CR yok). Betik (`faz5_L34_util.py prereg`) bu klasördeki
BÜTÜN `prereg*.md` dosyalarını kendi `*_sha256.txt` dosyalarıyla her fazın başında ve `final`'de denetler.
Deterministik; seed=0 yalnız kaydedilir.

## 0. Yapı ve öncelik

Bu kesin ön kayıt = (A) taslak metin `prereg_ek_draft.md` (aşağıdaki sha; hazırlık klasöründeki prereg_draft.md'nin CR'siz, bayt bayt
aynı kopyası) TAMAMIYLA + (B) critic 20261201-1900 "Kesin prereg.md için düzeltme listesi" maddeleri 1–10'un TAMAMI, definitions.md
Sürüm 1.5g'deki orchestrator karar metinleriyle (§2 aşağıda) + (C) ek kuru sınama (guardtest) sonucu (§3) + (D) gösterildi /
gösterilmedi listesi (§4). Çelişkide (B)–(D) taslağın (A) önüne geçer. Taslağın §9'undaki "açık noktalar" §2 madde 10 ve plan.md
kararıyla kapanmıştır (414 yorum satırı bu turda temizlenmez; Ö5 Seçenek B).

## 1. Dayanak ve sha'lar (kesinleştirme anında ölçüldü, 2026-12-01 17:51)

- state/definitions.md sha256 (kesinleştirme anında yeniden ölçüldü; critic 1900 K-h):
  8c17970b7312e745d52c791a9d499a2333b6a444b7d5420721b49d3fe83e8128 (taslaktaki 9c3dec7b… 1.5g eklenmeden önceki değerdir).
  Geçerli sürümler: 1.5, 1.5a, 1.5b, 1.5c, 1.5d, 1.5e, 1.5f, 1.5g.
- reviews/20261201-1900-critic.md sha256 01f242b375644f6fa8c431fdeadd00a72d95397ab08fccc710f85c3b280c3568.
- Ekler (bu klasörde, CR'siz; her birinin `<ad>_sha256.txt` dosyası var; asıllar results/L34_prep2/20261201-160840/ altında,
  asıllar da CR'siz ve sha'ları kopyalarla AYNI):
  - prereg_ek_draft.md   1b487486e3fe3569086d839a4a68de6898da0878e6f186273bd38b7b67785ee4 (asıl: prereg_draft.md)
  - prereg_ek_K5.md      d15c98bb6fa14bdc86ac5031bd7f612ac6ecb23638cafeb64d98c5e628bf97b9 (asıl: prereg_ek_K5.md)
  - prereg_ek_scripts.md 6870c520da997d022a044507a0ec85953fa98bc30784aa54277271275d905589 (asıl: prereg_ek_scripts.md)
- Donmuş tabanlar (taslak §2a ile aynı; kesinleştirme anında yeniden ölçüldü, 14/14 betik dosyası eşit):
  kaynak donması source_freeze_sha256.txt liste sha 73be1a1397bbce40109168b08db01ea9ad159c9ba269120eb16ab5855398d1ba (140 dosya);
  betik donması scripts_freeze_sha256.txt liste sha f56d6c2758e4901b066ad046b168a8839fc6423d9e2c0b65b418b620587a0fa7 (14 dosya);
  faz5_L34_run.sh 1472f53e…e227, faz5_L34_util.py c724842e…0958, faz5_L34_check_body.lean e76b1042…eb35.

## 2. Düzeltme listesi (critic 1900, 1–10) ve Sürüm 1.5g kararları

1. **(b) kapsam cümlesi (Ö1; 1.5g: "aynen girer; bu noktada 1.5f'nin TheoremA/Compose kural metninin yerine geçer").**
   "TheoremA ve Compose için (b) yalnız Aşama 2 sonrası değişiklikleri denetler: bitiş kopyasının sha'sı end_B'ye eşit olmalı,
   sonrasında yalnız mekanik _v13 adlandırması ve önceden sabit alias kümesine izin verilir. Aşama 2'nin bu iki dosyadaki
   değişikliklerinin dayanağı f′ (TheoremA değer girdileri), (h) (Compose bloğu) ve Aşama 2 kaydının (b) ölçütüdür (true; kayıt
   bütünüyle BAŞARISIZ, #406). Bu noktada §6, Sürüm 1.5f'nin TheoremA/Compose kural metninin yerine geçer."
   (§6 = taslağın §6'sı, prereg_ek_draft.md.)

2. **Başarısızlık planı (Ö2; 1.5g: critic 1900 madde 2 aynen).**
   - (i) Altyapı ya da ortam hatasında (zaman sınırı, PATH, bellek, taşıma): betikler değişmeden yeni damga ya da attemptN'de bütün
     fazlar yeniden koşulur. Bütün denemeler claims'e yazılır. Üst sınır 2 deneme; sonra kullanıcıya gidilir.
   - (ii) Ölçüt tasarım hatasında: kayıt BAŞARISIZ kalır; yeni ek, yeni donma ve yeni prereg gerekir.
   - (iii) Gerçek bir derleme, aksiyom, f′ ya da (b) farkında: MCOM süreci durur, kullanıcıya gidilir, Sürüm 1.5 4(f)'deki geri
     dönüş değerlendirilir.
   - RUN_LIMIT_S = 6900 değişmez; artırmak kullanıcı onayı ister.
   - Yeniden deneme kararını orchestrator verir; experimenter bir başarısızlıktan sonra kendiliğinden yeniden koşmaz.
   - attemptN "tam yeni koşu klasörü"dür: build da yeniden koşar (kaldığı yerden devam yok; taslak §3).

3. **Ek sha'ları (Ö4; 1.5g: sha'lar prereg.md'ye VE CR'siz kopyalar koşu klasörüne `prereg_ek_*.md` adlarıyla).** §1'de. Kopyalar
   yazıldıktan sonra hazırlık klasöründeki asıllara dokunulmaz. prereg_check bu klasördeki dört `prereg*.md` dosyasını denetler.

4. **Kuru sınama kapsamı (Ö3; 1.5g: ek kuru sınama L34'ün ÖNKOŞULUDUR).** Ek sınama yapıldı; sonuç ve sha §3'te, "gösterildi /
   gösterilmedi" listesi §4'te.

5. **Bağımsızlık cümlesi (1.5g: aynen girer).** f′ usul cümlesinin (taslak §5) yanına: "Check fazının f′, (b), axscan ve negatif test
   ölçütleri aynı kaynak ağacında kuru sınamada zaten true görüldü. L34'ün bağımsız katkısı temiz derleme, leanchecker ve donmuş
   betiklerle yeniden üretimdir."

6. **Sıra açıklaması.** "K5 kaynak düzenlemesi ekten önce yapıldı (prereg_ek_K5.md:3). (b) kümesi değişmedi. R′ eşitliği donmuş betikle
   doğrulandı (attempt2/bsrc_after_freeze.json)." (results/L34_prep2/20261201-160840/attempt2/bsrc_after_freeze.json sha256
   208d73f8a13841b9107dddb90536434bf8fd045dec9c6a76d4350d7af999ca56.) Bu, Sürüm 1.5f'deki "eki önce yazılır" kuralından bir
   sapmadır; küme değişmediği ve R′ eşitliği donmuş betikle bağımsız doğrulandığı için etkisi düşük kabul edilir.

7. **Kuru sınamanın donmuş betiklerle koştuğu.** "attempt2/env.txt:21-23 sha'ları scripts_freeze'e eşit." (Kesinleştirme anında yeniden
   okundu: 1472f53e…, c724842e…, e76b1042… = scripts_freeze_sha256.txt girdileri.)

8. **Geçerlilik tanımı (K-c, K-a; 1.5g).** Kayıt geçerli sayılır ancak ve ancak `metrics.json` → `all_criteria_true = true` VE koşu
   klasöründe FAILED.txt YOK. İkinci koşul `final` tarafından mekanik denetlenmez; bu kuralla uygulanır. Taşıma hatası (run.sh exit 3;
   `.lake/build` taşınamadı) FAILED sayılır — run.sh o dalda FAILED.txt'ye satır yazmasa bile.

9. **Küçük metin düzeltmeleri.**
   - "outside_order = 5 Pilot modülü (bilgi)" (K-b): `c_outside_closure_built` boş küme üzerinde true çıkabilir; 5 Pilot sayısı bu
     ölçütte denetlenmez, dolaylı olarak b ölçütündeki çağrı sayısı ve denetim dosyasının Pilot importuyla kapanır. Kayıtta
     outside_order.txt'nin 5 Pilot modülünü içerdiği bilgi olarak raporlanır.
   - "(b) ve d′ token taraması final fazında hesaplanır" (K-e): `metrics_check`, run.sh `final` fazında çağrılır; kaynak final başında
     ve metrics'ten sonra doğrulanır.
   - "d331fd85 bilgi; (h) bu koşunun üreticisiyle karşılaştırır" (K-f): taslak §2'deki d331fd85… bir ölçüt sabiti değildir.
   - definitions.md sha'sı kesinleştirme anında yeniden ölçüldü (K-h): §1.
   - (K-d) `phase_started_<faz>.txt` prereg denetiminden ÖNCE yazılır; prereg eksikken çalıştırılan faz o klasörde "yanar", tekrar
     attemptN ister (guardtest (i)/(iii) bunu gösterdi).
   - (K-g) envinfo 14 betikten 7'sini loglar; ölçüt verify ile yapılır, envinfo yalnız bilgi.

10. **Ö5 kararı (1.5g): Seçenek B.** Kaynak dokunulmaz; depo README'sine (v1.1.0) "Notes on source comments" bölümü:
    ExplicitFormulaGRH:9-10, LeftEdge:4-5, ExplicitFormula:357-358'deki "L11 not yet in Lean" yorumları eskidir (L11 kanıtlı:
    Analytic/L11.lean:330, L11_statement_holds); yorumlardaki "geçersiz" = "superseded pre-registration version" (yanlış değil,
    aşılmış). limits'e not. README notu ve limits maddesi L34'ten bağımsız olarak, gönderimden önce yapılır; L34'ün ölçütü değildir.

## 3. Ek kuru sınama (guardtest) — önkoşul, SAĞLANDI

- Klasör: results/L34_prep2/20261201-160840/guardtest/ (hazırlık aracı code/scripts/L34_guardtest_util.py sha256
  c5a1b93b861ce629b87265c7af788f2f6267d2504d57d29cfe03c569662df87f; donmuş betikler değişmedi, yalnız içe aktarıldı/çağrıldı).
- result.txt sha256 46410ea5c2daa5595fb383360c4e7957388681d9acf2fd152f3929ca88e50a9a (result_sha256.txt); result.json
  f014a8e1e1a265858200a4848f721eccacf17e6b9743c89290a24ad331ca67c8; btests.json 61ab555e…f318; pilot.json c665fbe4…4447;
  guards.json 8a225e4a…33ea.
- Sonuç: HEPSİ BEKLENDİĞİ GİBİ (all_ok = true), ilk denemede:
  - (b) kontrol: değişmemiş kopya → true; gerçek ağaç + donma → true (tree_equals_freeze true).
  - (b) Statement'ta fazladan literal (`22737 / 100000` → `22738 / 100000`, D1_BMOR) → false (Statement literal_only false; set_ok true).
  - (b) TheoremA'ya alias dışı kod satırı → false (asama2_end_then_rename_alias false; alias_set_ok true, fazladan satır yakalandı).
  - (b) Compose'dan alias satırının silinmesi → false (alias_set_ok false).
  - def listesi: kontrol eşit; Statement'a ve Hypotheses'e sentetik `def l34GuardExtra` → equal false (iki ayrı durum).
  - pilot > 0: Pilot import etmeyen denetim girdisi Lean'de koştu (exit 0, 17.1 s): `L34_AXSCAN 5681 0 0 … pilot=0` →
    axscan_ok(need_pilot) false; pilot şartı olmadan true. Kontrol (attempt2 dry_pilot.out, pilot=103) → true.
  - run.sh (i) prereg yok → exit 4, FAILED.txt "early exit: prereg.md / prereg_sha256.txt missing"; (ii) prereg sha yanlış →
    exit 4, FAILED.txt "early exit: prereg check", verify çağrılmadı; (iii) aynı faz tekrar → exit 2, FAILED.txt ve
    phase_started değişmedi. Üç çağrıda da derleme başlamadı (moved_build/build_order/env yok, old_build yok).
  - `.lake/build` (<data>/cache/lean/.lake/build; code/lean/.lake bağlantısı) dört anlık görüntüde aynı:
    1096 dosya, 1107957817 bayt, listing sha 7657ae7f…b462, sha+ad listesi sha 9c6fb909…82b8, dizin mtime değişmedi.

## 4. Gösterildi / gösterilmedi (critic 1900 §2, Ö3)

Hem true hem false yönü GÖSTERİLDİ:
- f′ (true: 37 gerçek girdi, 3 ws varyantı; false: 3 hyp, 3 lit, 3 binlit, gövdesi değişmiş bağımlılık) — attempt2/dry_test.txt.
- j′ (üç durum), d′ (dört durum), (iv) lake sorry, negatif test mekanizması, final sentetik (geçen/bozuk) — attempt2/dry_test.txt.
- (b) comment_only kuralı (D2_BW gövdesi) ve küme ihlali (küme dışı yorum) — attempt2/dry_test.txt.
- (b) literal_only kuralı (Statement) — guardtest.
- (b) iki adımlı kural: alias dışı kod satırı (TheoremA) ve alias silme (Compose) — guardtest.
- def listesi eşitliği (Statement ve Hypotheses) — guardtest.
- pilot > 0 — guardtest.
- run.sh korumaları: prereg yok → exit 4 + FAILED; prereg sha yanlış → exit 4 + FAILED; aynı faz tekrar → exit 2;
  `.lake/build` taşınmadı/değişmedi — guardtest.

GÖSTERİLMEDİ (yalnız true yönü görüldü ya da hiç koşulmadı; kodu okuyarak doğru kabul edilir):
- (b) `tree_equals_freeze = false` dalı (ağaç donmadan farklı) ve `base_sha_ok = false` / `asama2_end_sha_ok = false` dalları.
- (b) literal_only'nin Final ve Chebyshev için false yönü (aynı kod yolu; yalnız Statement ile gösterildi).
- (b) iki adımlı kuralda alias'ın yanlış eşlenmesi (ALIAS_RE grup 1 ≠ grup 3) ve kod satırı silinmesi dalı.
- run.sh: kaynak ya da betik verify uyuşmazlığında erken çıkış (exit 4) — yalnız prereg dalı gösterildi.
- run.sh: bir ek dosyasının (`prereg_ek_*.md`) sha'sı tutmadığında ya da dosyada CR olduğunda erken çıkış — yalnız prereg.md sha'sı
  ile gösterildi (aynı döngü).
- run.sh: `.lake/build` taşıma hatası dalı (exit 3) ve zaman sınırı (RUN_LIMIT_S) dalları.
- `c_outside_closure_built`'in boş küme üzerinde true çıkması (K-b; bilgi olarak raporlanır).
- "FAILED.txt yok" koşulunun mekanik denetimi (yok; §2 madde 8 kuralıyla uygulanır).

## 5. Koşu planı (taslak §3 ile aynı; görev bölünmesi)

- Koşu 1: `bash code/scripts/faz5_L34_run.sh --run results/faz5_L34/20261201-1751 --phase build` (seed varsayılan 0).
- Koşu 2 (lc) ve Koşu 3 (check + final) ayrı çağrılarla, orchestrator tarafından sırayla başlatılır.
- Ölçütler taslak §4'teki adlarla; hepsi true olmalı. Yalnız bilgi kalemleri taslak §4 sonundaki gibi.
