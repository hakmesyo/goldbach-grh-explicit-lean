# Ön kayıt eki — L34 betik düzeltmeleri (hazırlık-2)

Yazıldı: 2026-12-01, <internal>. faz5_L34 betiklerinin HERHANGİ bir değişikliğinden ÖNCE. Dayanak: <internal> Sürüm 1.5f
(betik değişikliklerinden önce <internal> tarafından yazıldı), <internal> 20261201-1700 C1, C2, Soru 2, 5, 6, K2.

## Değişiklik öncesi sha'lar (arşiv: results_big/L34_prep2/20261201-160840/scripts_pre_edit/; liste scripts_sha256_pre_edit.txt)

- code/scripts/faz5_L34_run.sh          baf9c0ecac9a30392f84c38138304adbe3ee1603b99465cf8e2f8cf8bccc32c1
- code/scripts/faz5_L34_util.py         8db9254b228ee84a201ccbe2bc7e2866f3e5ae01109d3e60219573f6ff1acb73
- code/scripts/faz5_L34_check_body.lean 17dd0a799b2092a030754e4d9de7bc2eeb1bcbdb7c689ed27e42117c957141ef

Dosyalar yerinde düzenlenir (<internal> kural 11: sürüm kopyası açılmaz); eski sürümler yukarıdaki arşivde, sha'larıyla.

## Planlanan değişiklikler (yalnız bunlar)

1. PREP yolu → results/L34_prep2/20261201-160840 (SRC_FREEZE, SCRIPTS_FREEZE bu damgada).
2. C1 `final`: `final --pre` metrics_final_pre.json yazar, FAILED.txt YAZMAZ; son `final` metrics.json yazar ve ölçüt
   false ise FAILED.txt'ye EKLER (ekleme kipi). run.sh: verify(pre) → metrics → final --pre → verify(post) → final.
3. C2 (b) `b_source_tree` (check fazı metrikleri, ölçüt): kaynak ağacı = SRC_FREEZE (iki yönlü) ve SRC_FREEZE ile Aşama 2
   taban listesi (results/faz5_iplus2/20261201-135324/base_sources_sha256.txt) karşılaştırılır; değişen küme = 1.5f'nin
   14 dosyası (K5 eki: küme değişmez); eklenen/silinen 0. Kurallar (R′ = R1–R5, dize sabitleri kod):
   Statement/Final/Chebyshev: R′(yeni) = R′(taban) içinde `22 / 5`→`311 / 100`, taban sayısı 2/2/3 (Aşama 2 ön kaydı §1);
   Close2cBasic, LemmaUAnalytic, Basic, Close2c, Close2d, Montage, Const44Axioms, Hypotheses, VarAssembly: R′ eşit;
   TheoremA, Compose: iki adım — (A2) Aşama 2 bitiş kopyası (results_big/L34_prep/20261201-150405/base_pre_edit) sha'sı
   Aşama 2 sources_sha256_end_B.txt girdisine eşit; (prep) R′(yeni) = R′(Aşama 2 bitiş) + mekanik _v13 adlandırma +
   yalnız `@[deprecated] alias` satırları (L34_prep_util.renamed_expected/RENAMES, değiştirilmeden). Compose (i+)
   bloğu ayrıca (h) ölçütünde (blok sha = üretici).
   Taban metni araması (f′ ve (b)): Aşama 2 taban kopyası → L34_prep düzenleme-öncesi kopyası → L34_prep2 düzenleme-öncesi
   kopyası → güncel dosya; seçilen metnin sha'sı HER durumda Aşama 2 taban listesine eşit olmalı (yoksa false).
4. f′ ekleri: Statement.lean ve Hypotheses.lean'deki BÜTÜN `def`'ler F_ENTRIES'e "value" girdisi olarak eklenir (taban
   literal sayısı 0; mainTheorem/corollary 1, zaten vardı). Ölçüte ek: iki dosyadaki `def` adlarının mekanik listesi
   betikteki listeyle aynı olmalı.
5. Tam aksiyom taraması Pilot'u kapsar: denetim dosyası `import Goldbach` + 5 `import Goldbach.Pilot.*`; check_body
   `L34_AXSCAN` satırına `pilot=<n>` (Goldbach.Pilot.* modüllerinden taranan sabit sayısı) eklenir; ölçüt pilot > 0.
6. Kanıt koruma: her faz başında `<run>/phase_started_<faz>.txt` varsa betik çıkar (exit 2); tekrar yeni damga ya da
   `<run>/attemptN/` (tam yeni koşu klasörü). BIG ve _progress yolları results/ altındaki göreli yoldan türetilir.
   mem_stop_<faz> faz başında silinir (yalnız results_big denetim dosyası).
7. Erken çıkış: build/lc/check/final başında prereg, kaynak (src) ve betik (scripts) denetimi; biri tutmazsa faz
   çalışmaz (exit 4) ve FAILED.txt'ye satır EKLENİR.
8. Kuru sınama ekleri (dry fazı): final sentetik testi (geçen koşu → FAILED.txt yok, metrics.json all true; bozuk koşu →
   FAILED.txt var, önceden yazılmış satır korunur, --pre FAILED yazmaz); bağlayıcı-literal varyantları (D1_used ve
   Statement.D1_BMOR değerlerinde `5 / 7 ≤ T`→`5 / 8 ≤ T`; final_theoremA tipinde `4 * 10 ^ 18 ≤ X`→`4 * 10 ^ 17 ≤ X`)
   → false; gövdesi değişmiş bağımlılık (sentetik: ifade ad-düzeyinde f′ true, bağımlılığın kendi f′'si false; (b)
   sentetik ağaçta Hypotheses.lean `D2_BW` gövdesi değişince false); Pilot axscan (pilot > 0, standart dışı 0);
   (b)'nin gerçek kaynak ağacına karşı koşusu → true.

## Değişiklik sonrası sha'lar

Değişiklikten SONRA ölçülüp aşağıya eklenecek (bu bölüm sonradan eklenir; yukarıdaki plan değişmez). Kuru sınamadaki
her uygulama düzeltmesi için ÖNCE aşağıya bir satır ve L34_prep2_util.py shapatch ile hesaplanan yeni sha yazılır.

### S0 — ilk uygulama (2026-12-01 16:20:53'te ölçüldü; değişiklikten SONRA eklendi)
- code/scripts/faz5_L34_run.sh          1472f53e5839f37cc93a8ce879f407e6001b51cad3adf9a6db8ec5b6a3b5e227
- code/scripts/faz5_L34_util.py         c724842ec2f283f9e29ec36cf968f9adc73e8a362464b3e7d239253c37610958
- code/scripts/faz5_L34_check_body.lean e76b1042e14dd1e7282bf5cbcaa0ff335e4fe397e1068db51ab9601ee75ceb35
- hazırlık araçları (L34 ölçütü değil): L34_prep_devbuild.sh 3ddd8cab…dbc31 (yalnız ilerleme dosyası adı, PROG_NAME);
  L34_prep2_util.py d171d012…e323 (yeni); L34_prep2_k5scan.py 3df33426…0424 (yeni).
- Planın dışında yapılan bir şey: drylean etiketinde 1.5d (i) taban-taban maddesine <internal> 1700 K1 notu eklendi (yalnız metin).

### Kuru sınama uygulama düzeltmeleri (her biri değişiklikten ÖNCE yazılır)

(Devam oturumunda eklendi, 2026-12-01 ~17:40.) YOK. Lean kuru sınaması attempt2/ altında ilk denemede HEPSİ True geçti
(attempt2/dry_test.txt sha fa0b5e54…ad7b); S0'dan sonra L34 ölçüt betiklerinde hiçbir değişiklik yapılmadı.

### Devam notu ve betik donması (2026-12-01, devam oturumu)
- İlk oturum geliştirme derlemesinde (59/89) kesildi (YARIM_oturum_kapandi.txt). Devam attempt2/ altında; donma listeleri betikteki
  PREP yolu gereği bu klasörün köküne YENİ dosya olarak yazıldı.
- scripts_freeze_sha256.txt: 14 dosya, liste sha f56d6c2758e4901b066ad046b168a8839fc6423d9e2c0b65b418b620587a0fa7. L34_prep
  donmasının 13 dosyası + code/scripts/L34_prep_util.py (1c42a194…; faz5_L34_util.py bunu içe aktarıyor: renamed_expected, RENAMES).
  Üç L34 betiği S0 sha'larıyla aynı; diğer 10 dosya L34_prep donmasıyla aynı.
- source_freeze_sha256.txt: 140 dosya, liste sha 73be1a1397bbce40109168b08db01ea9ad159c9ba269120eb16ab5855398d1ba (L34_prep donmasından
  fark yalnız K5'in iki dosyası).
- Hazırlık aracı L34_prep2_util.py S0'da d171d012… idi, şu an 7d7e12c2… (S0'dan sonra, 16:21'de değişmiş; eski sürüm arşivlenmemiş;
  L34 ölçüt betiği değil, donmada yok).
