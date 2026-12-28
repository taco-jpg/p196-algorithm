export function checkAuthor(T,H){
 const C=[],c=(name,ok)=>C.push({name,ok:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),A=JSON.parse(T.api),M=JSON.parse(T.metadata),S=T.source,U=T.audit,E=A.endpoints;
 const get=(s,n)=>{const tag="theorem "+n,i=s.indexOf(tag),a=i+tag.length,b=s.indexOf(":=",a);if(i<0||b<0)throw Error("Missing "+n);return s.slice(a,b);};
 const ex=[...U.matchAll(/^example([\s\S]*?):= by\s+exact ([A-Za-z0-9_.]+)\s+([\s\S]*?)(?=^example|^#print)/gm)];
 c("two-public-endpoints",E.length===2&&(S.match(/^theorem /gm)||[]).length===2&&ex.length===2);
 c("whole-source-pin",eq(H(S),A.source_pin)&&H(S).bytes===6730);
 c("whole-audit-pin",eq(H(U),A.audit_pin)&&H(U).bytes===4651);
 c("exact-current-origin",A.source_origin_commit==="099853c0bcd17c2a4215d2f3fc4580b547f2cd00"&&A.audit_origin_commit===A.source_origin_commit);
 for(let i=0;i<E.length;i++){const e=E[i],r=get(S,e.split(".").pop()),q=ex.find(x=>x[2]===e);
 c("raw-source-map:"+i,r===A.raw_public_types[e]&&eq(H(r),A.public_type_pins[e])&&H(r).bytes===[320,3505][i]);
 c("trimmed-source-map:"+i,r.trim()===A.full_public_types[e]&&H(r.trim()).bytes===[314,3499][i]);
 c("raw-imported-map:"+i,q&&q[1]===r&&q[1]===A.raw_expanded_types[e]&&eq(H(q[1]),A.expanded_type_pins[e]));
 c("trimmed-imported-map:"+i,q&&q[1].trim()===A.full_expanded_types[e]);
 c("complete-explicit-callers:"+i,q&&eq(q[3].trim().split(/\s+/),A.argument_order[e])&&A.argument_order[e].length===[16,11][i]&&A.explicit_argument_counts[e]===[16,11][i]);
 c("both-axiom-print-commands:"+i,S.includes("#print axioms "+e)&&U.includes("#print axioms "+e));}
 const parent=get(T.parentSource,A.parent_endpoint.split(".").pop()),raw=A.raw_public_types[E[1]],ob=get(T.obstructionSource,A.obstruction_endpoint.split(".").pop());
 c("entire-parent3467-literal",parent===A.parent_raw_type&&H(parent).bytes===3467&&raw.startsWith(parent));
 c("only38-conclusion-bytes-added",raw===parent+"∧\n      (a = 1 → u = 1 → v = b) "&&H(raw.slice(parent.length)).bytes===38);
 c("no-new-full-interface-hypotheses",raw.slice(0,raw.indexOf(":\n    (k-3)"))===parent.slice(0,parent.indexOf(":\n    (k-3)"))&&eq(A.argument_order[E[1]],["k","W","j","d","hcanon","hW","hj","h0","h1","h2","h3"]));
 c("same-s-exact-clock-width",S.includes("(k-4) (W-1) u a b v s hcanS hWS hbb hvb hbv")&&S.includes("have hs := hpreS"));
 c("jzero-retained-guard-used",S.includes("by_cases hj0 : j = 0")&&S.includes("exact (huone hu1 hj0).1"));
 c("jone-retained-zero-pair-used",S.includes("have hj1 : j = 1 := by omega")&&S.includes("obtain ⟨hb0,hv0,_ht1⟩ := hjone hj1"));
 c("existing-width4-actual-obstruction",ob.includes("(hW : 4 ≤ W)")&&ob.includes("(h2 : columnSum d W 2 % 2 = 1)")&&ob.includes("(h3 : columnSum d W 3 = 18)"));
 c("same-row-obstruction-call",S.includes("apply OneSixSharedFamilySelector.actual196_no_ten_fourteen_odd_eighteen\n    k W d hcanon hW h0"));
 c("unequal-pair-is-zero-one",S.includes("have hb0 : b = 0 := by omega")&&S.includes("have hv1 : v = 1 := by omega")&&S.includes("rw [h2,hb0]\n  decide"));
 c("width-boundary-is-donor-handled",T.obstructionSource.includes("have hW4 : W = 4 := by omega")&&T.obstructionSource.includes("have hi : W-1-0 = 3 := by omega"));
 c("all-four-complete-joins-retained",(raw.match(/∀ i : Nat, i < W →/g)||[]).length===4);
 c("all-old-witness-data-assembled",S.includes("hcanS,haS,hWS,hgS,hnextS,hjoinS,hpreS,hlowS,hhighS,hjone,huone,\n    hselector"));
 c("no-helper-reproof-or-holes",!/^private (?:def|theorem)/m.test(S)&&!/\b(?:sorry|admit|native_decide|unsafe|norm_num)\b|^\s*(?:axiom|opaque)\b/m.test(S));
 c("only-two-source-imports",eq(S.match(/^import .+$/gm),["import P196.Actual196NongrowthAdjacency.OneSixSharedFamilySelector","import P196.Actual196NongrowthAdjacency.TenThirteenFiveEvenFourStepFrontier"]));
 c("one-imported-module",eq(U.match(/^import .+$/gm),["import "+A.module]));
 c("metadata-current",eq(M.source,H(S))&&eq(M.audit,H(U))&&M.added_bytes===38&&M.retained_parent_raw_literal_prefix===true);
 c("source-only-qualification",A.native_acceptance===false&&M.native_acceptance===false&&M.status==="SOURCE_ONLY_UNCOMPILED"&&M.original196_status==="UNDECIDED");
 return {schema:"p196-four-step-selection-author-checks-v1",checks:C,checks_passed:C.filter(x=>x.ok).length,checks_failed:C.filter(x=>!x.ok).length,native_acceptance:false,qualification:"Source/API and same-witness attachment checks only; genuine review and Lean compilation remain pending."};
}
