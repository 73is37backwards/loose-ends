"""Check both presentations of the bit table without using the generator."""
from itertools import combinations
from pathlib import Path
import math
import re
r=Path(__file__).resolve().parents[1]
tex=(r/'paper.tex').read_text()
a=tex.index('\\begin{verbatim}')+len('\\begin{verbatim}')
b=tex.index('\\end{verbatim}',a)
word=int(''.join(tex[a:b].split()),16)
src=(r/'lean'/'witness.lean').read_text()
colex=int(re.search(r'Nat\.testBit (\d+) ',src).group(1))
assert word.bit_length()<=969 and colex.bit_length()<=969
for i,(a,b,c) in enumerate(combinations(range(19),3)):
    pos=math.comb(c,3)+math.comb(b,2)+a
    assert (word>>(968-i)&1)==(colex>>pos&1),(a,b,c)
print('All 969 printed lexicographic bits agree with the compiled colexicographic definition.')

