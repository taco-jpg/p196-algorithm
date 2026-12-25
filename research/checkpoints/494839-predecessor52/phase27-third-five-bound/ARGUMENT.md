# Original phase27 third bound and phase28 third10 exclusion

Status: independent source/math/API review PASS; compilation, official replay and endpoint audit pending. The direct phase25 core dependency has passed source review but remains uncompiled and unreplayed.

For original caps and each independent base offset b=0,80,160, write Q_t=rows[b+t]. The single public endpoint proves

5 <= Q_27[2] and Q_28[2] != 10.

No extra width or carry hypothesis is supplied. Accepted WidthSix provides every required depth3 projection.

## Exact pending core

Terminal25SecondTwelve.caps_phase25_to28_seconds, source c04b9e4186824574f7ebc7e273e4579923cd5171, gives Q_26[1]=5, Q_27[1]=13 and Q_28[1]=7 on these same rows. Its source-only review is 8c1deb7a9ec0a3aacbeee09773aa4accd0e42e3d and final descriptor is bb19f445030a350230606bfdf5729877ea8bbdbf. The core also records depth2 carries; this proof does not identify either of them with a depth3 inlet.

Accepted ExceptionalHead supplies original26/27 heads17/14. The accepted bulk-head API supplies original28 head9 independently for all three offsets.

## Same original26 depth3 edge

Write z=Q_26[2] and c=H_26(3). The actual projected edge is

partialEdgeB 26 [17,5,z] [14,13,Q_27[2]] c = true.

Both z<=18 and c<=1 come from this edge. Its third coordinate is

Q_27[2] = z%10 + (5+(z+c)/10)%10.

The actual quotient (z+c)/10 is at most1, so the second summand is exactly5 or6. The first summand is nonnegative. Consequently Q_27[2]>=5. This strengthens the earlier lower4 result specifically by using the completed phase25 core's second26=5 conclusion.

## Separate original27 depth3 edge

Now write z=Q_27[2] and c=H_27(3), preserving the new source row and inlet. The actual edge is

partialEdgeB 27 [14,13,z] [9,7,Q_28[2]] c = true.

Its second coordinate is 4+(13+(z+c)/10)%10=7. With the actual quotient bounded by1, this forces (z+c)/10=0. The third coordinate is

Q_28[2] = (z+1)%10+(z+c)%10.

Since z>=5 and z+c<10, the z=9 branch forces c=0 and emits9. This valid coefficient9 wrap remains. Otherwise z<=8, both residues are unwrapped, and Q_28[2]=2*z+c+1>=11. Thus Q_28[2] is9 or at least11, and in particular it cannot be10.

## Scope and provenance

Four private structural declarations are exact credited copies from the phase25 core. Two new scalar lemmas and one original-caps adapter establish the public conjunction. Every inlet is the actual highCarry of its own row and depth; the proof uses no chosen suffix, tail-lemma contradiction, census, solver, compiler, replay or ref mutation. The result does not exclude all original caps or any complete D-family branch. It is separate from the active priority8 and frozen43 cohorts.

Independent review receipt: 6dc340c5cfd625e48c524babef20f55ccacc03ce. The original pending descriptor, argument and report are preserved in the final package.
