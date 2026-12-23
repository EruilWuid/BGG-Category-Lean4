import VersoManual
import VersoBlueprint.PreviewManifest
import BGGBlueprint.Blueprint

open Verso Doc
open Verso.Genre Manual

-- The whole-book render model visits shared proof prerequisites many times.
-- This setting applies only to collecting and serializing documentation metadata.
set_option maxHeartbeats 0 in
def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc BGGBlueprint.Blueprint)
    (["--without-tex", "--without-html-single", "--with-html-multi"] ++ args)
    (extensionImpls := by exact extension_impls%)
    (config := {
      extraCss := ["body .bp_build_metadata { display: none !important; }"]
    })
