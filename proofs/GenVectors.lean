import JsonSpec
def main : IO Unit := do
  for (name, text) in JsonSpec.allGenerated do
    IO.FS.writeFile ("../test/" ++ name) text
