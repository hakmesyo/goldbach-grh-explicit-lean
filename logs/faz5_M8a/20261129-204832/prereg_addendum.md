# ADDENDUM 1 — faz5_M8a ikinci kayıt (20261129-204832) (`date`: 2026-11-29 20:48:43'ten sonra, bu kayıttan önce yazıldı)

`prereg.md` ilk kaydınkiyle (20261129-203831) bayt bayt aynıdır (sha256 d32cd858…78bc). Ölçüt, eşik ve ayar DEĞİŞMEDİ.

1. İlk kayıt 20261129-203831 BAŞARISIZ: betik hatası (build_order.txt CRLF → hedef adı sonunda `\r` → `unknown target`); hiçbir
   modül derlenmedi (ayrıntı: o klasörde `prereg_corrections.md`). Düzeltme yalnız uygulamada: `m8a_util.py topo` LF yazar; sürücü
   sırayı `tr -d '\r'` ile okur; `.lake/packages` taraması tek geçiş.
2. Önbelleksiz başlangıç durumu: Goldbach'ın `.lake/build`'i ilk kayıtta `<data>/results_big/faz5_M8a/
   20261129-203831/old_build`'e taşındı (1032 dosya; liste sha256 d652f49d…cd03). O andan bu kayda kadar Goldbach derlemesi
   yapılmadı (yalnız `lake --no-build build` tanı çağrıları; derleme yapmaz). Bu kayıtta adım 1 `.lake/build`'i yok bulursa
   `moved_build.txt`'de "moved_files: 0 (build dir absent before the move)" ve "build_dir_after_move: absent" yazar; ölçüt (a) bu
   durumda ilk kaydın `moved_build.txt`'si ile birlikte okunur. (b) ölçütü (her modül bu koşuda tam bir kez "Built", ilk durum
   satırı Built) önbelleksiz başlangıcın asıl kanıtıdır.
3. Kayıt girdisi olmayan duman testi: `lake -v --no-cache --no-build build Goldbach.Analytic.CurveSegment` → exit 3, "target is
   out-of-date and needs to be rebuilt" (hedef çözülüyor; derleme yok).
