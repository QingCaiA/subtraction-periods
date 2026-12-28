"""Read just the inequality glyph from the archived dvips output. Does not execute PostScript."""
import gzip, re, hashlib, pathlib, sys
raw=pathlib.Path(sys.argv[1]).read_bytes()
digest=hashlib.sha256(raw).hexdigest()
if digest!='68b513ae3bdb9ba1ddee941d7a8b97a04663a2950865bb7d721f8ccb946f2c86':
    raise ValueError("different edition")
src=gzip.decompress(raw)
page=src.split(b'%%Page: 62 67',1)[1].split(b'%%Page:',1)[0]
print("compressed SHA256",digest)
print("dvips, printed p. 62, page 67")
print(re.search(rb'FJ\(n\)d FK\(\\025\)g FO\(5\)',page)[0].decode())
# /I advances the previous /D character code by one. 025 octal = 21 decimal.
font=src.split(b'/FK 29 113 df',1)[1]
buf=bytes.fromhex(re.search(rb'>\s*20\s+D<([0-9A-F\s]+)>\s*I',font)[1].decode())
w,h=buf[-5:-3]
bits=iter(buf[:-5])
line=bytearray((w+7)//8)
rows=[]
# Literal decoding of the row operations in the dvips /pl table.
while len(rows)<h:
    p=rep=0
    while True:
        op,n=divmod(next(bits),18)
        if op in (0,1,2,3,12,13):
            if op in (0,1,12,13): p+=n
            size=1 if op<2 else n+1 if op<4 else 2
            for _ in range(size):
                line[p]=next(bits)
                p+=1
        elif op in (4,5,6,7):
            p+=n
            x=line[p]
            if op<=5: line[p]=1 if x==0 else 254 if x==255 else ((x*2)&255)|(x&1)
            else: line[p]=128 if x==0 else 127 if x==255 else (x//2)|(x&128)
            p+=1
        elif op==8:p+=n+1
        elif op==9:rep=n
        elif op in (10,11):
            line[p:p+n+1]=bytes([255 if op==10 else 0])*(n+1)
            p+=n+1
        elif op!=14:raise ValueError(op)
        if op in (1,3,5,7,9,13,14):break
    rows+=[''.join(format(x,'08b') for x in line)[:w]]*(1+rep)
print(f"FK 21: {w} x {h} pixels, reduced by OR over 2 x 3 cells")
for i in range(0,h,3):
    print("".join("#" if any("1" in r[j:j+2] for r in rows[i:i+3]) else " "
                  for j in range(0,w,2)).rstrip())
