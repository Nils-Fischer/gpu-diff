import re,sys
def expand(s):
    s=s.replace('CXP','+ta: Xd.Tree, +ha: Nat, +tb: Xd.Tree, +hb: Nat, +n: Nat, +m: Nat, +z: Nat, +bb: Nat').replace('CX','ta, ha, tb, hb, n, m, z, bb')
    s=s.replace('LENS(','List.length(&2, Step, ').replace('LENT(','List.length(&2, Xd.Tree, ').replace('LENR(','List.length(&2, Xd.Rec, ').replace('LENB(','List.length(&2, Bool, ').replace('LEN(','List.length(&2, Nat, ')
    s=s.replace('APPS(','List.append(&2, Step, ').replace('APPB(','List.append(&2, Bool, ').replace('APP(','List.append(&2, Nat, ')
    s=re.sub(r'\bLS\b','List<&2, Step>',s); s=re.sub(r'\bLG\b','List<&2, Xd.Grp>',s); s=re.sub(r'\bLT\b','List<&2, Xd.Tree>',s); s=re.sub(r'\bLH\b','List<&2, Xd.Hunk>',s); s=re.sub(r'\bLR\b','List<&2, Xd.Rec>',s); s=re.sub(r'\bLN\b','List<&2, Nat>',s); s=re.sub(r'\bLB\b','List<&2, Bool>',s)
    return s
sys.stdout.write(expand(sys.stdin.read()).replace('REV(','List.reverse(&2, Nat, '))
