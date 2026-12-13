import JsonSpec.Emit
import JsonSpec.FieldErrors
import JsonSpec.Calendar
import JsonSpec.Stamps
import JsonSpec.WriterText
import JsonSpec.Codecs

namespace JsonSpec
def allGenerated : List (String × String) :=
  JsonSpec.FieldErrors.generated ++
  JsonSpec.Calendar.generated ++
  JsonSpec.Stamps.generated ++
  JsonSpec.WriterText.generated ++
  JsonSpec.Codecs.generated
end JsonSpec
