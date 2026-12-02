"""Standalone finite certificates for Rule 30 reset grammars (sections 51,57).

This file neither imports nor executes the original project verifier.
Low-bit cylinders are tuples, normalized by a binary prefix trie.
"""
if not __debug__:
    raise SystemExit("Run without -O: assertions are essential certificate checks.")

from functools import cache
from itertools import product
import json


def local(a,b,c):
    return a ^ (b | c)


def bits(n,w):
    return tuple((n>>j)&1 for j in range(w))


def integer(word):
    return sum(x<<j for j,x in enumerate(word))


def determined_step(word,g):
    return tuple(local(g if i==0 else word[i-1],word[i],word[i+1])
                 for i in range(len(word)-1))


def projected(states,g,width):
    return {integer(determined_step(bits(v,width)+(e,),g))
            for v in states for e in (0,1)}


def drive(states,word,width=9):
    outputs=[]
    for g in map(int,word):
        masks={(1-g)*(v&1) for v in states}
        outputs.append(str(next(iter(masks))) if len(masks)==1 else '?')
        states=projected(states,g,width)
    return states,''.join(outputs)


def normalize(cylinders):
    tree={}
    for word in cylinders:
        node=tree
        for bit in word:
            if None in node:
                break
            node=node.setdefault(bit,{})
        else:
            node.clear()
            node[None]=True
    def reduced(node,prefix):
        if None in node:
            return {prefix}
        left=reduced(node[0],prefix+(0,)) if 0 in node else set()
        right=reduced(node[1],prefix+(1,)) if 1 in node else set()
        if left=={prefix+(0,)} and right=={prefix+(1,)}:
            return {prefix}
        return left|right
    return frozenset(reduced(tree,()))


@cache
def single_inverse(word,g):
    if not word:
        return frozenset({()})
    answer=[]
    w=len(word)
    for a,b in product((0,1),repeat=2):
        candidate=[None]*(w+1)
        candidate[w-1:w+1]=[a,b]
        for j in range(w-1,0,-1):
            candidate[j-1]=word[j]^(candidate[j]|candidate[j+1])
        if local(g,candidate[0],candidate[1])==word[0]:
            answer.append(tuple(candidate))
    return frozenset(answer)


@cache
def reverse_step(cylinders,g):
    return normalize(w for target in cylinders for w in single_inverse(target,g))


def intersect(cylinders,prefix):
    out=[]
    for word in cylinders:
        overlap=min(len(word),len(prefix))
        if word[:overlap]==prefix[:overlap]:
            out.append(word if len(word)>=len(prefix) else prefix)
    return normalize(out)


def valuation(cylinders,d):
    return intersect(cylinders,(0,)*d+(1,))


@cache
def back_black(target,b):
    states=frozenset({target})
    for _ in range(b): states=reverse_step(states,1)
    return states


@cache
def back_odd(target,b,s):
    if s==0:
        return valuation(back_black(target,b),0)
    return valuation(reverse_step(back_odd(target,b,s-1),0),0)


@cache
def source_cylinders(target,b,h,d):
    states=back_odd(target,b,h-d)
    for v in range(1,d+1):
        states=valuation(reverse_step(states,0),v)
    return states


def cyclic_scc(graph):
    vertices=sorted(graph)
    n=len(vertices)
    ix={v:i for i,v in enumerate(vertices)}
    reach=[sum(1<<ix[w] for w in graph[v]) for v in vertices]
    for k in range(n):
        for i in range(n):
            if (reach[i]>>k)&1: reach[i]|=reach[k]
    out=set()
    for i,v in enumerate(vertices):
        if (reach[i]>>i)&1:
            out.add(frozenset(vertices[j] for j in range(n)
                             if (reach[i]>>j)&1 and (reach[j]>>i)&1))
    return out


def basic_pinning():
    for n in range(2048):
        w=bits(n,11)
        for _ in range(9): w=determined_step(w,1)
        assert w==(0,1)
    assert projected({2},1,2)=={2}
    thresholds=(8,8,15,8,15,15,15,15)
    final=(2,0,4,0,1,1,1,1)
    states=set(range(1,1024,2))
    sizes=[]
    for h in range(29):
        sizes.append(len(states))
        for b,(minimum,d) in enumerate(zip(thresholds,final),1):
            if h<minimum: continue
            for n in states:
                row=bits(n,10)
                for _ in range(b): row=determined_step(row,1)
                assert row[:d+1]==(0,)*d+(1,)
        nxt=projected(states,0,10)
        if h==28: assert nxt==states
        states=nxt
    return {'nine_black_completions':2048,'odd_white_image_sizes':sizes}


def long_white():
    for width in range(1,5):
        for g in (0,1):
            for target in product((0,1),repeat=width):
                brute={x for x in product((0,1),repeat=width+1)
                       if determined_step(x,g)==target}
                assert set(single_inverse(target,g))==brute
    capture=[]
    for b in range(1,9):
        states=back_black((0,)*14,b)
        for _ in range(17): states=reverse_step(states,0)
        assert not states
        capture.append(b)
    f=(2,0,4,0,1,1,1,1)
    canonical=set(f)
    outside=set(range(14))-canonical
    graph={d:set() for d in outside}
    labels={}
    checked=0
    for d in range(14):
        for b in range(1,9):
            for h in range(17,d+15):
                for e in range(14):
                    checked+=1
                    if not source_cylinders((0,)*e+(1,),b,h,d): continue
                    if d in canonical:
                        assert e==f[b-1]
                    elif e in outside:
                        graph[d].add(e)
                        labels.setdefault((d,e),set()).add((h,b))
    hard={3,7,9}
    assert cyclic_scc(graph)=={frozenset(hard),frozenset({10})}
    assert labels[10,10]=={(17,3)}
    assert set().union(*(labels[d,e] for d in hard for e in hard
                            if (d,e) in labels))=={(17,3),(17,7)}
    states={(d,(0,)*d+(1,)+(r,s)) for d in hard for r,s in product((0,1),repeat=2)}
    refined={v:set() for v in states}
    for e,target in states:
        for d in hard:
            for h,b in labels.get((d,e),set()):
                possible=source_cylinders(target,b,h,d)
                for source in states:
                    if source[0]==d and intersect(possible,source[1]):
                        refined[source].add((e,target))
    assert cyclic_scc(refined)=={frozenset({(3,(0,0,0,1,0,0))})}
    return {'capture_black_lengths':capture,'transition_queries':checked,
            'scalar_sccs':[sorted(s) for s in sorted(cyclic_scc(graph),key=lambda s:min(s))],
            'refined_scc':[[d,integer(w)] for d,w in next(iter(cyclic_scc(refined)))],
            'exterior_states':len(outside)-3+12}


def mixed_grammars():
    tail='1100000010'
    def allowed(h): return h in (1,5,7) or h>=9
    def block_image(incoming,check=False):
        current,_=drive(incoming,'1111')
        union=set();h=0
        while True:
            if check: assert {n&1 for n in current}=={int(h>0)}
            if allowed(h):
                out,mask=drive(current,tail)
                union|=out
                if check: assert mask=='0011111100'
            nxt=projected(current,0,9)
            if nxt==current and h>=9: return union,h
            assert h<=21
            current=nxt;h+=1
    states=set(range(512));sizes=[512];cutoffs=[]
    for i in range(5):
        nxt,h=block_image(states,i==4)
        sizes.append(len(nxt));cutoffs.append(h)
        if i==4: assert nxt==states
        states=nxt
    assert sizes==[512,89,83,75,67,67]
    assert cutoffs==[11,21,21,21,21]
    A='111101100000010';B='111110110000001010000010'
    states=set(range(512));sizesAB=[512]
    for _ in range(6): states,_=drive(states,A);sizesAB.append(len(states))
    assert sizesAB==[512,89,75,53,45,40,38]
    aa,ma=drive(states,A);bb,mb=drive(states,B)
    assert aa==states and bb<=states and len(bb)==34
    assert ma=='000000011111100' and mb=='000000001111110000111100'
    write='1111000110001010000'
    w=tuple(j%2 for j in range(38));out=[]
    for g in map(int,write):
        out.append((1-g)*w[0]);w=determined_step(w,g)
    assert len(w)==19 and integer(w)==192425
    assert ''.join(map(str,out))=='0000011001110001111'
    # The 19-bit cylinder for indefinitely many following alternating steps.
    reached={192425};pending=[192425]
    while pending:
        start=pending.pop()
        for high in product((0,1),repeat=4):
            w=bits(start,19)+high
            observed=[]
            for t in range(4):
                observed.append((1-(t%2))*w[0])
                w=determined_step(w,t%2)
            assert observed==[1,0,0,0]
            target=integer(w)
            if target not in reached: reached.add(target);pending.append(target)
    assert len(reached)==29
    return {'Wh_image_sizes':sizes,'Wh_white_fixed_points':cutoffs,
            'six_A_image_sizes':sizesAB,'A_mask':ma,'B_mask':mb,
            'controlled_alternation_cylinder':192425,'alternating_states':len(reached)}


if __name__=='__main__':
    print(json.dumps({'status':'All finite reset certificates passed.',
                      'scope':'Not a proof of arbitrary singleton center nonperiodicity.',
                      'basic':basic_pinning(),'long_white':long_white(),
                      'mixed':mixed_grammars()},sort_keys=True,indent=2))
