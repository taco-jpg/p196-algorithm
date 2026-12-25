# Original26/27/28 bound

Status: independently source-reviewed Lean source; canonical compilation, replay 和 endpoint audits pending.

Fix an original cap and one independent offset b∈{0,80,160}; all rows and carries below are actual quantities at that offset. The accepted head results give heads26=17,27=14,28=9,29=17. The moving28 edge gives second28=7. Write actual27=[14,a,z,…], actualH27(3)=c, actual28=[9,7,q,…].

The first two stationary27 output equations are
4+(14+floor((a+floor((z+c)/10))/10)) mod10=9
and (a+1) mod10+(a+floor((z+c)/10)) mod10=7.
The first forces the intervening carry1. The bounded digit inverse then gives a=13 and floor((z+c)/10)=0. Its third equation is
q=(z+1) mod10+(z+c) mod10.

Now write the SAME original26 prefix as[17,A,Z], with its actual depth3 carry C. The second output13 forces A∈{5,14}. The third output z has a high-side summand at least5 when A=5, and at least4 when A=14. Thus z≥4.

Since floor((z+c)/10)=0, z+c<10. If z=9, c=0 and the exact wrapped output is q=9. Otherwise z≤8, so neither remainder wraps and q=2z+c+1≥9. This retains the boundary case instead of incorrectly imposing z≤8.

The physical adapter derives every displayed prefix using caps_window_partial_edge on the SAME actual rows. WidthSix provides depths2/3. No independent suffix inlet, unknown-row periodicity, added axiom or ordinary196 entry bridge is assumed.
