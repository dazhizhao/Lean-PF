import LeanChecker

-- The CLI expands LeanPF to all descendants. Use the same exact-module kernel replay here.
#eval do
  replayFromImports `LeanPF
  IO.println "replayed LeanPF"
