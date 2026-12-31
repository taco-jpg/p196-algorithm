return function check(I,H){
const checks=[],ck=(name,b)=>checks.push({name,pass:!!b}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),s=I.build.source,f=I.build.full,a=I.build.imported,c=JSON.parse(I.build.contracts)[0],p=JSON.parse(I.plan),old=JSON.parse(I.build.parent_plan);
for(const k of ["source","full","imported","contracts"])ck("selected "+k,eq(H.pin(I.build[k]),I.expected[k]));
ck("plan pin",eq(H.pin(I.plan),I.expected.plan));ck("builder pin",eq(H.pin(I.builder),I.expected.builder));
for(const[b,pin]of [[I.build.parent_plan,"756a91afe237217d3e0d443ba2d86275326a23c6"],[I.parent_source,"db1c348a6eaed5adc927842c1fb661e632fbacdc"],[I.first_source,"aaa7ab06133679fb256099f5fc4a21eb1324c5bd"],[I.lift_source,"24c2d96d2f94ab7010a120ce8f84b99c00ba695d"],[I.nat_draft,"4d78af70a5f161c547d66cfc6d03e808df75a38a"]])ck("literal supplier "+pin,H.pin(b).git_blob===pin);
ck("scalar draft exact",s.includes(I.nat_draft));
ck("public API",c.header==="(t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 7=[7,1,4,9,4,9,3])\n    (zero : columnSum d n 7=0) (nine : columnSum d n 8=9) :\n    columnSum d n 9=9 ∨ columnSum d n 9=17 ∨ columnSum d n 9=18"&&c.arguments==="t n d can head zero nine");
ck("source full header",s.includes("theorem actual_first_k_zero_nine_tenth_cases\n    "+c.header+" := by\n  obtain"));
ck("full instantiated type",f.includes("example "+c.header+" :=\n  "+c.name+" "+c.arguments));
ck("imported audit",a==="import P196.Direct196Overflow.COneAOneG47FirstKTenth\n#check "+c.name+"\n#print axioms "+c.name+"\n");
ck("no new finite proof",!s.includes("decide +kernel")&&!s.includes("private theorem raw_")&&!s.includes("private theorem previous_raw"));
for(const fragment of [
"reuseG47FirstKTenthCap[raw_first_checked]","reuseG47FirstKTenthCap[raw_second_shape_checked]",
"reuseG47FirstKTenthCap[room_of_head]","reuseG47FirstKTenthCap[flat_one_one_zero]",
"reuseG47FirstK[one_fifteen_five_absent]","[List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]",
"⟨a,A,canA,nextA,mapA,upperA,memberA⟩","⟨b,B,canB,nextB,mapB,upperB,memberB⟩",
"(t-2) B b canB (by omega)","(emitted : 9=(x+1)%10+(x+b)%10) : x=14 ∧ b=0",
"rw [mapA 8 (by omega),nine,low8A","have low9A : carry (columnSum a A) 9=1",
"(columnSum b B 6=4 ∨ columnSum b B 6=13)","(emitted : 9=(x+(s+a)/10)%10+(s+h)%10)",
"(emittedNext : 14=(y+v)%10+(x+b)%10)","(reverse : h=(x+b)/10)","(reverseNext : b=(y+c)/10)",
"(ordinary : v=(x+(s+a)/10)/10)","(emittedLast : out=z%10+(y+c)%10) : 8≤out",
"have sourceCases : x=5 ∨ x=14","have yNine : y=9","have lastZero : c=0",
"reverse7B ordinary8B reverse8B emitted7B emitted8B emitted9B",
"have aNineLower := growing_nine_fourteen_lower","have aNineUpper : columnSum a A 9≤9",
"rw [far9A,show A-1-9=A-10 by omega]","rw [mapA 9 (by omega),low9A",
"reuseG47FirstK[flat_one_zero_cannot_emit_zero]"
])ck("source join "+fragment,s.includes(fragment));
ck("three growing emissions",(s.match(/reuseG47FirstKLift\[growing_emission\]/g)||[]).length===3);
ck("both high M8 cases retained",(s.match(/have yHigh : y=18/g)||[]).length===2);
ck("no unsafe or ambiguous substitutions",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(s)&&!s.includes("subst out")&&!s.includes("subst y")&&!s.includes("subst v"));
ck("1/0/2/1",eq(p.ordered_native_events,[1,0,2,1])&&(s.match(/^#print axioms /gm)||[]).length===1&&(f.match(/^#print axioms /gm)||[]).length===1);
ck("plan reproduced",eq(new Function(I.builder)()(I.build,H),p));
for(const[m,r]of Object.entries(old.providers))ck("literal qualified "+m,eq(p.providers[m],r));
for(const[m,r]of Object.entries(old.pending_providers))ck("literal pending "+m,eq(p.pending_providers[m],r));
ck("pending cap",eq(p.pending_providers[old.targets[0].module],old.targets[0]));
ck("all imports",eq(p.targets[0].imports,[...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]))&&p.standard_roots.includes("Lean"));
const rows={...p.providers,...p.pending_providers,[p.targets[0].module]:p.targets[0]},order=new Map(p.topological_order.map((m,i)=>[m,i]));
ck("all graph rows",Object.entries(rows).every(([m,r])=>eq(p.graph[m],r.imports)&&r.imports.every(d=>!rows[d]||order.get(d)<order.get(m))));
ck("85+2+target88",p.provider_count===85&&p.pending_provider_count===2&&p.node_count===88&&p.reachable_node_count===88&&Object.keys(rows).length===88);
ck("151edges",p.project_import_edges===151&&Object.values(p.graph).reduce((n,ds)=>n+ds.filter(d=>rows[d]).length,0)===151);
ck("uncompiled",p.status==="SOURCE_ONLY_UNCOMPILED"&&p.targets[0].object===null);
return{schema:"P196_G47_FIRST_K_TENTH_AUTHOR_RESULT_V1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_ONLY":"FINDING",checks:checks.length,failed:checks.filter(x=>!x.pass),comparisons:checks,native_calls:0,provider_replays:0,new_inverse_values:0,scalar_enumerations:0};
};
