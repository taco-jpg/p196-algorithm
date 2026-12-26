function reviewNonzero(i,H,parse,fullAudit){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),c=i.config,s=i.source.content,a=i.audit.content,ds=parse(s),rows=fullAudit(s,a,c.module,parse),row=rows[0];
 function balanced(t){const stack=[],pairs={")":"(","]":"[","}":"{"};for(let n=0;n<t.length;n++){const ch=t[n];if("([{".includes(ch))stack.push(ch);else if(Object.prototype.hasOwnProperty.call(pairs,ch)&&stack.pop()!==pairs[ch])return false;}return stack.length===0;}
 for(const role of ["source","audit"]){const r=i[role],p=H(r.content),e=c[role];add(role+" exact paired origin",r.commit===c.pair);add(role+" exact path",r.path===c.prefix+"/sources/"+e.name);for(const k of ["bytes","sha256","git_blob"])add(role+" complete "+k,p[k]===e[k]&&r[k]===e[k]);add(role+" Git aliases",r.api_git_blob===p.git_blob&&r.git_blob_sha1===p.git_blob);}
 add("actual current pair commit",i.pair_metadata.sha===c.pair);
 add("actual paired immutable tree",i.pair_metadata.tree.sha===c.tree);
 add("actual sole intended parent",same(i.pair_metadata.parents.map(x=>x.sha),[c.parent]));
 add("exact two added source paths",i.pair_tree_delta.exact===true&&i.pair_tree_delta.deltas.length===2&&i.pair_tree_delta.deltas.every(x=>x.status==="added"&&[i.source.path,i.audit.path].includes(x.path)));
 add("only one public theorem",ds.length===1&&ds[0].kind==="theorem"&&!ds[0].private);
 add("one complete imported audit",rows.length===1);
 add("complete raw source audit equality",row.raw_public_type===row.raw_audit_type);
 add("source raw1911 and trim1905",H(row.raw_public_type).bytes===1911&&H(row.raw_public_type.trim()).bytes===1905);
 add("all thirteen arguments",same(row.arguments,["k","W","a","c","d","hk","hcanon","hW","hab","hcb","h0","h1","h2"]));
 add("exact full imported application",row.application.replace(/\s+/g," ")===row.endpoint+" "+row.arguments.join(" "));
 add("public source delimiter balance",balanced(row.raw_public_type));
 add("full audit delimiter balance",balanced(row.raw_audit_type));
 add("exact current endpoint",row.endpoint===c.module+".actual196_ten_four_five_nonzero_growing_incoming_profile");
 const providerModules=["P196.Actual196NongrowthAdjacency.TenFourFiveAffineIncomingProfile","P196.Actual196NongrowthAdjacency.NineFourteenZeroObstruction"];
 add("exact two public provider imports",same(s.match(/^import .+$/gm),providerModules.map(x=>"import "+x)));
 add("audit imports only consumer",same(a.match(/^import .+$/gm),["import "+c.module]));
 add("exact source namespace",same(s.match(/^namespace .+$/gm),["namespace "+c.module])&&s.endsWith("end "+c.module+"\n"));
 add("source simple axiom print resolves",same(s.match(/^#print axioms .+$/gm),["#print axioms "+ds[0].name])&&s.lastIndexOf("#print axioms")<s.lastIndexOf("end "+c.module));
 add("audit full axiom print",same(a.match(/^#print axioms .+$/gm),["#print axioms "+row.endpoint]));
 for(const role of ["source","audit"]){const text=i[role].content;add(role+" exact four safeguard options",same(text.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));add(role+" no proof escape",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|sorryAx/.test(text));}
 const prs={};
 for(const [key,p] of Object.entries(i.providers)){
  const peer=JSON.parse(p.peer.content),type=fullAudit(p.source.content,p.audit.content,peer.module,parse);
  prs[key]={peer,type};
  for(const role of ["source","audit","peer"]){const r=p[role],h=H(r.content);add(key+" "+role+" complete hash identity",h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob===r.git_blob&&h.git_blob===r.api_git_blob);}
  add(key+" genuine source schema",peer.schema==="p196-independent-source-api-review-v1");
  add(key+" genuine native-pending status",peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.native_acceptance===false);
  add(key+" genuine paired origin",peer.reviewed_commit===p.source.commit&&peer.source.commit===p.source.commit&&peer.audit.commit===p.audit.commit&&p.source.commit===p.audit.commit);
  for(const role of ["source","audit"])add(key+" "+role+" genuine exact pin",["bytes","sha256","git_blob"].every(k=>peer[role][k]===p[role][k])&&peer[role].git_blob_sha1===p[role].git_blob);
  add(key+" genuine has no blockers",peer.checks_failed===0&&peer.blockers.length===0);
  add(key+" exact full1 provider",type.length===1&&peer.endpoints.length===1&&type[0].endpoint===peer.endpoints[0]);
  add(key+" provider raw type matches peer",peer.raw_public_types[type[0].endpoint]===type[0].raw_public_type);
  add(key+" provider audit raw type matches peer",peer.raw_expanded_types[type[0].endpoint]===type[0].raw_audit_type);
  add(key+" complete trimmed maps match",peer.full_public_types[type[0].endpoint]===type[0].raw_public_type.trim()&&peer.full_expanded_types[type[0].endpoint]===type[0].raw_audit_type.trim());
  add(key+" exact source audit type equality",type[0].raw_public_type===type[0].raw_audit_type&&peer.full_expanded_audit_matches_public_type_byte_for_byte===true);
  add(key+" corrected actual delimiters balanced",balanced(type[0].raw_public_type)&&balanced(type[0].raw_audit_type));
 }
 add("corrected Ten provider origin is ba06",i.providers.tenfour.source.commit==="ba06d35439e541c9f93c1344960830221da1a52b");
 add("current Ten peer is genuine e188",i.providers.tenfour.peer.commit==="e188bd323d39250d8416d5866d39039ff9ea6f1d");
 add("NineZero exact current origin",i.providers.ninezero.source.commit==="9cbff7cc9f4e69fb3ae82ee4751a92a47576a385");
 add("NineZero current genuine peer",i.providers.ninezero.peer.commit==="6c07acabf9ac641262ba7346f503f77390f0957a");
 const pt=prs.tenfour.type[0].raw_public_type,start=pt.indexOf("((c = 0 ∧ ∃ h : Nat, h ≤ 1"),end=pt.indexOf("(c = 0 ∧ 6 ≤ L",start),removed=pt.slice(start+1,end),forward=(pt.slice(0,start+1)+pt.slice(end)).replace("(hk : 0 < k)","(hk : 2 ≤ k)");
 add("exact single zero-arm removal and clock strengthening",start>=0&&end>start&&forward===row.raw_public_type);
 const weak=row.raw_public_type.replace("(hk : 2 ≤ k)","(hk : 0 < k)");
 add("complete public-type inverse",weak.slice(0,start+1)+removed+weak.slice(start+1)===pt);
 add("exact recorded complete type frame",i.type_delta.provider_type===pt&&i.type_delta.current_type===row.raw_public_type&&i.type_delta.removed_zero_arm_and_separator===removed&&i.type_delta.forward_exact&&i.type_delta.inverse_exact);
 const body=ds[0].text.slice(ds[0].text.indexOf(":=")+2),ten=prs.tenfour.type[0].endpoint,zero=prs.ninezero.type[0].endpoint;
 add("direct exact Ten provider application",body.includes(ten+"\n      k W a c d (by omega) hcanon hW hab hcb h0 h1 h2"));
 add("Ten provider called once",body.split(ten).length===2);
 add("same full predecessor selected once",body.includes("obtain ⟨hW6, r, L, hcanonR, ha, hL, hwidth, hcols, hcases⟩"));
 add("same full predecessor fields returned",body.includes("refine ⟨hW6, r, L, hcanonR, ha, hL, hwidth, hcols, ?_⟩"));
 add("nongrowing arm preserved directly",body.includes("rcases hcases with hng | hg\n  · exact Or.inl hng"));
 add("growing mode width and a0 preserved",body.includes("rcases hg with ⟨hmode, hLW, ha0, hbranches⟩")&&body.includes("refine Or.inr ⟨hmode, hLW, ha0, ?_⟩"));
 add("only zero growth arm separated",body.includes("rcases hbranches with hzero | hsurviving"));
 add("surviving disjunction returned unchanged",body.trim().endsWith("· exact hsurviving"));
 add("exact zero prefix destructured from actual branch",body.includes("rcases hzero with ⟨_hc0, _h, _hh, hhead, _hlow, _hhigh, _hfive, _hsix⟩"));
 add("prefix0 projected from same list",body.includes("have hp0 : columnSum r L 0 = 9 := (List.cons.inj hhead).1"));
 add("prefix1 projected from same list",body.includes("(List.cons.inj (List.cons.inj hhead).2).1"));
 add("prefix2 projected from same list",body.includes("(List.cons.inj (List.cons.inj (List.cons.inj hhead).2).2).1"));
 add("NineZero called once",body.split(zero).length===2);
 add("NineZero exact SAME predecessor application",body.includes(zero+"\n          (k-1) L r (by omega) hcanonR (by omega) hp0 hp1 hp2"));
 add("positive predecessor clock explicitly available",row.raw_public_type.includes("(hk : 2 ≤ k)")&&row.raw_public_type.includes("Canonical (orbit 196 (k-1)) r L"));
 add("required predecessor width available",row.raw_public_type.includes("5 ≤ L")&&prs.ninezero.type[0].raw_public_type.includes("(hW : 4 ≤ W)"));
 add("no width or row rebinding",!/\bsubst\b|\brename_i\b|let r|let L/.test(body));
 add("no new scalar declaration or private supplier copy",ds.length===1&&ds.every(x=>!x.private));
 add("only saved text static operations",Object.values(i.operations).every(x=>x===0));
 const ep=row.endpoint;
 return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,module:c.module,endpoints:[ep],full_public_types:{[ep]:row.raw_public_type.trim()},full_expanded_types:{[ep]:row.raw_audit_type.trim()},raw_public_types:{[ep]:row.raw_public_type},raw_expanded_types:{[ep]:row.raw_audit_type},explicit_argument_counts:{[ep]:13},argument_order:{[ep]:row.arguments},type_pins:{raw:H(row.raw_public_type),trimmed:H(row.raw_public_type.trim())}};
}
