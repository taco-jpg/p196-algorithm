function inspect(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact};")(),checks=[];
 function ck(n,c){if(!c)throw Error(n);checks.push(n);}
 for(const k of["current","selectedSuccessor","twoRank","grandparent","actualGuards"]){const b=H.utf8(I[k].raw);ck(k+" exact Git",H.gitBlob(b)===I[k].pin.git_blob);ck(k+" exact bytes",b.length===I[k].pin.bytes);ck(k+" exact SHA256",H.sha256(b)===I[k].pin.sha256);}
 const current=P.decl(I.current.raw,"theorem actual196_older_third_seventeen_one_five_two_seven_four_three_nongrowing_return");
 const successor=P.decl(I.selectedSuccessor.raw,"theorem actual196_older_third_seventeen_one_five_two_seven_four_three_whole_future");
 const rank=P.decl(I.twoRank.raw,"theorem actual196_incoming_clock00111_two_rank_refined");
 const growth=P.decl(I.grandparent.raw,"theorem actual196_growth");
 const all=P.decl(I.actualGuards.raw,"theorem actual_high_seventeen_zero_all_guards");
 const transport=P.decl(I.actualGuards.raw,"theorem actual_seven_step_guards");
 ck("current and successor exact original24 domain",current.domain===successor.domain);
 ck("ancestor retains same conditional24 domain",P.compact(current.domain)===P.compact(rank.domain));
 ck("hcurrent is an original caller",current.names.includes("hcurrent")&&P.compact(current.domain).includes("[1,7,15,11,r]"));
 ck("growth entry still assumes target membership",P.compact(growth.domain).includes("wordPrefix(columnSumdL)5∈growthTargets"));
 ck("all-guards public has seven conditional callers",all.names.length===7&&P.compact(all.domain).includes("Canonical(orbit196(t-3))fW"));
 ck("all-guards result retains Pal/F7/F8 conditions",P.compact(all.result).startsWith("Palindrome(orbit196(t+7))→columnSumfW7=17→columnSumfW8=0→"));
 ck("clock transport has exact t-3 plus7 equality",P.compact(transport.body).includes("havehTime:t-3+7=t+4"));
 ck("clock transport canonical S at t+4",P.compact(transport.body).includes("Canonical(orbit196(t+4))s(W+4)"));
 let n=P.prop(current.result).right,outer=[];while(n.kind==="arrow"){outer.push(n.left.raw);n=n.right;}
 ck("outer selected branch has three conditions",outer.length===3&&n.kind==="exists");
 const witnessBinders=n.binders,fields=P.spine(n.body),canonical=fields.slice(0,4).map(x=>x.raw),widths=fields.slice(4,10).map(x=>x.raw);
 let rich=fields[fields.length-1],inner=[];while(rich.kind==="arrow"){inner.push(rich.left.raw);rich=rich.right;}
 ck("rich branch retains three further conditions",inner.length===3&&rich.kind==="exists");
 const runs=[...current.result.matchAll(/FullProfiledRun/g)].map(m=>current.result.slice(Math.max(0,m.index-180),m.index+250));
 ck("one held FullProfiledRun occurrence",runs.length===1);
 ck("held FullProfiledRun is an input to a conditional bound",P.compact(runs[0]).includes("FullProfiledRun(t+6)runWidth3terminalstart→"));
 ck("held FullProfiledRun has separate cut guard",P.compact(runs[0]).includes("13≤matchedStop→"));
 const namespaces=k=>[...I[k].raw.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]);
 return{schema:"bounded-global-entry-genealogy-report-v1",status:"GLOBAL_ENTRY_UNBOUND_IN_INSPECTED_AUTHORITIES",checks:checks.length,checked_identities:checks,scope:I.scope,external_global_caller:I.external_global_caller,source_bindings:Object.fromEntries(["current","selectedSuccessor","twoRank","grandparent","actualGuards"].map(k=>[k,I[k].pin])),known_entry:{endpoint:"actual196_older_third_seventeen_one_five_two_seven_four_three_nongrowing_return",arity:24,complete_domain:current.domain,ancestor:{source:I.twoRank.pin,endpoint:"actual196_incoming_clock00111_two_rank_refined",arity:24,complete_domain:rank.domain},growth_ancestor:{source:I.grandparent.pin,endpoint:"actual196_growth",arity:9,complete_domain:growth.domain}},selected_history:{outer_conditions:outer,witness_binders:witnessBinders,canonical_rows:canonical,width_relations:widths,F_prefix:fields[10].raw,further_conditions:inner,matched_stop_binder:rich.binders},clock_binding:{public_namespace:namespaces("actualGuards"),public_endpoint:"actual_high_seventeen_zero_all_guards",public_complete_domain:all.domain,private_transport_endpoint:"actual_seven_step_guards",private_complete_domain:transport.domain,canonical_futureS:"Canonical (orbit 196 (t+4)) s (W+4)",palindrome_clock:"t+7",held_FullProfiledRun_clock:"t+6",held_FullProfiledRun_occurrence:runs[0],external_substitution:"The external global caller's time variable is not bound here. These literal clocks must be matched to that caller; no external T=t+6 or T=t+7 equation is inferred."},unbound_obligations:["Bind an exact immutable original global caller to the six canonical rows at t-5 through t and to hL, r bounds and hcurrent.","Supply the selected outer and rich-history conditions, or typed complementary exclusions, from that same caller.","Retain the earlier and later complementary branches; preserving them as conjuncts or implications is not a proof that each complement is excluded.","The new wholeW conclusion is a necessary consequence under its stated selected branch; it is not a global K3/not-nine leaf or a contradiction."],negative_scope:"No matching global-entry supplier was identified in these inspected authorities. This does not assert that no such theorem exists elsewhere.",new_source_theorems:0,source_mutations:0,native:0,old_suite_replay:0,new_enumeration:0};
}