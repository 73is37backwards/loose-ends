"""Split original object definitions into cacheable helpers and single models."""
import re
from data import BLOCK

# The only shared interface. The full source keeps its original Kit for the
# drawing tests; generated files expand that Kit with the helpers they need.
KIT = ("S tube band plate lathe sheet wall axis toDir TAU V def ring ball box disc "
       "rod wire slab range grid leaf weave arch frame flower pose inset flow divs tau "
       "gcd prime octs semis TIP pairs arrow perm column wheel gem moment curve steep LIMIT")


def split(source):
    definitions = list(BLOCK.finditer(source))
    core = re.sub(r"\n+", "\n", BLOCK.sub("", source))
    core, exports = re.subn(r"root\.Kit = \{[^}]*\};", "root.Kit = { " + ", ".join(KIT.split()) + " };", core)
    if exports != 1 or any(m[1] == "core" for m in definitions):
        raise ValueError("could not separate the model kit, or reserved slug core is in use")
    files = {"assets/models/core.js": core}
    for model in definitions:
        # Keep the entire definition byte-for-byte, in the same strict scope.
        # Only the small destructuring preamble is repeated.
        files[f"assets/models/{model[1]}.js"] = (
            "(function (kit) {\n  'use strict';\n  const {" + ", ".join(KIT.split()) + "} = kit;\n" +
            model[0] + "\n})(Kit);\n"
        )
    return files
