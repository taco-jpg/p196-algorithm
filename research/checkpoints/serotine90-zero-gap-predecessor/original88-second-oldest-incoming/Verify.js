function verifyOriginal88SecondOldest(I) {
  const U=Function(I.utility_factory)(),P=Function(I.parser+"\nreturn {declaration,parseExpression,flattenRight,maskComments};")();
  const checks=[],id=s=>U.rawIdentity(U.utf8Encode(s)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function ck(name,condition){checks.push({name,passed:!!condition});}
  const files=Object.fromEntries(I.files.map(f=>[f.role,f])),api=JSON.parse(files.api.body),cl=JSON.parse(files.closure.body),contract=JSON.parse(files.contract.body);
  for(const f of I.files){const x=id(f.body);ck("file:"+f.role,x.bytes===f.bytes&&x.sha256===f.sha256&&x.computed_git_blob===f.git_blob);}
  const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),rows=new Map(cl.rows.map(r=>[r.module,r])),edges=[];
  for(const [m,s] of Object.entries(I.sources)){const r=rows.get(m),x=id(s),im=imports(s);ck("source:"+m,!!r&&x.bytes===r.bytes&&x.sha256===r.sha256&&x.computed_git_blob===r.computed_git_blob);ck("imports:"+m,!!r&&eq(r.imports,im));for(const dep of im){ck("closed:"+m+"->"+dep,dep==="Std"||typeof I.sources[dep]==="string");if(I.sources[dep])edges.push({from:m,to:dep});}}
  ck("44nodes",Object.keys(I.sources).length===44&&rows.size===44&&cl.nodes===44);ck("63edges",edges.length===63&&cl.edges===63&&eq(edges,cl.project_edges));
  const order=cl.topological_modules;ck("completeTopology",order.length===44&&new Set(order).size===44&&Object.keys(I.sources).every(m=>order.includes(m)));for(const e of edges)ck("topological:"+e.from+"->"+e.to,order.indexOf(e.to)<order.indexOf(e.from));
  ck("selected820f",id(I.sources["P196Research82.Source35OriginalRowIdentification"]).computed_git_blob==="820f9161294eb2400dc804a1ec668f3666795492");
  const pins={bound_source:"589138f6bfd6b49db5005b1d2b7c91c8bf20bb21",bound_audit:"f1571e1630a6fbc1ec9850b41eab6d80e9ebeda6",triple_source:"aba7fafec1e6aa64aa35cb1242b0c9f38fea5ade",triple_audit:"bc540d7b91b0335e0b3df1299fd189ab41aee7e0",actual_source:"ef1cda32bf1471e8140bc936d9fcffa5b2fdee81",actual_audit:"6ca23016af3d60dbaca9cd216f1346195ea38bcf"};
  for(const [r,p] of Object.entries(pins))ck("selected:"+r,id(files[r].body).computed_git_blob===p);
  const ds={};let arity=0;
  for(const e of api.endpoints){const s=files[e.role+"_source"].body,a=files[e.role+"_audit"].body,d=P.declaration(s,e.name),example=d.header.replace("theorem "+e.name,"example");ds[e.role]=d;arity+=d.arguments.length;
    ck("completeType:"+e.role,e.full_header===d.header&&e.result===d.result&&eq(e.arguments,d.arguments)&&e.arity===d.arguments.length);
    ck("completeAudit:"+e.role,e.full_example_header===example&&a.includes(example+" :=")&&eq(imports(a),[e.module]));
    ck("endpointPool:"+e.role,I.sources[e.module]===s&&eq(id(s),e.source)&&eq(id(a),e.audit));
    ck("axioms:"+e.role,a.includes("#print axioms "+e.qualified_name));
    const mask=P.maskComments(s).replace(/#print axioms[^\n]*/g,"");ck("noEscape:"+e.role,!/\b(?:sorry|admit|axiom|native_decide|run_tac|by_contra)\b/.test(mask));ck("onePublicEndpoint:"+e.role,[...mask.matchAll(/^theorem\s+/gm)].length===1);
  }
  ck("3full34",arity===34&&eq(api.endpoints.map(e=>e.arity),[7,9,18])&&api.scope.new_modules===3);
  ck("reviewedRootSuppliers",api.root_classifier_peer==="8966aedeaabb2726a1c101d699e7818a03d26d3d");
  const actual=files.actual_source.body,ad=ds.actual,parentMod="P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestIncomingSixProfiles",parent=P.declaration(I.sources[parentMod],"original88_retained_oldest_six_predecessor_profiles");
  ck("parentC3",id(I.sources[parentMod]).computed_git_blob==="c3f1614498d3c8e4d15bf6011cdbdb8edd1fc8e1");
  ck("unchangedOriginal18Caller",ad.arguments.length===18&&ad.prefix.replace("original88_retained_second_oldest_actual_predecessor","NAME")===parent.prefix.replace("original88_retained_oldest_six_predecessor_profiles","NAME"));

  const ob=P.flattenRight(P.parseExpression(parent.result).root,"∧"),nb=P.flattenRight(P.parseExpression(ad.result).root,"∧");ck("fourActualBlocks",ob.length===4&&nb.length===4);for(let j=0;j<3;j++)ck("literalOldBlock:"+j,ob[j].raw===nb[j].raw);
  function flat(n,out=[]){if(n.kind==="∃"){for(const g of n.binder.match(/\([^()]*\)/g)||[n.binder]){const s=g.replace(/^\(/,"").replace(/\)$/,""),at=s.indexOf(":");if(at<0)throw Error("binder");for(const name of s.slice(0,at).trim().split(/\s+/))out.push({kind:"witness",name,type:s.slice(at+1).trim()});}return flat(n.body,out);}if(n.kind==="∧"){out.push({kind:"fact",raw:n.left.raw});return flat(n.right,out);}out.push({kind:"fact",raw:n.raw});return out;}
  const old=flat(ob[3]),now=flat(nb[3]);ck("173To183",old.length===173&&now.length===183);for(let j=0;j<173;j++)ck("sameTerm:"+j,eq(old[j],now[j]));
  ck("allTermsInventoried",eq(api.actual_fourth_terms,now));ck("14To16Witnesses",old.filter(x=>x.kind==="witness").length===14&&now.filter(x=>x.kind==="witness").length===16);
  const extra=[{kind:"witness",name:"z",type:"Nat → Nat"},{kind:"witness",name:"Z",type:"Nat"},{kind:"fact",raw:"Canonical (orbit 196 (t-23)) z Z"},{kind:"fact",raw:"Admissible Z (columnSum z Z)"},{kind:"fact",raw:"nextWidth (columnSum z Z) Z = U"},{kind:"fact",raw:"∀ j, j < U → nextColumns (columnSum z Z) Z j = columnSum u U j"},{kind:"fact",raw:"4 ≤ Z"},{kind:"fact",raw:"Z = U"},{kind:"fact",raw:"carry (columnSum z Z) Z = 0"},{kind:"fact",raw:"FiveLeadingSelectedTripleProfile (columnSum z Z) (columnSum u U) Z"}];
  for(let j=0;j<extra.length;j++)ck("addedActualField:"+j,eq(extra[j],now[173+j]));
  const labels=old.map((x,j)=>x.kind==="witness"?x.name:"hRetained"+String(j).padStart(3,"0"));
  ck("sameTupleDestruct",actual.includes("obtain ⟨"+labels.join(", ")+"⟩ := hSelected"));
  ck("sameTupleConstruct",actual.includes("exact ⟨hPrior, hAge, hFirst, "+labels.join(", ")+", z, Z, hzCan, hzAdm, hzWidth, hzJoin, hZFour, hZU, hzNG, hTriple⟩"));
  ck("lateTimeBinding",old[158].raw==="110 ≤ t"&&actual.includes("have hLate : 110 ≤ t := hRetained158"));
  ck("retainedCanonicalU",old[163].raw==="Canonical (orbit 196 (t-22)) u U"&&actual.includes("rw [hStep]\n    exact hRetained163"));
  ck("derivedTimeIdentity",actual.includes("have hTime : (t-23)+1 = t-22 := by omega")&&actual.includes("(LychrelCertificates.orbit_add 196 (t-23) 1).symm")&&actual.includes("simpa only [hTime] using h"));
  ck("genuinePositivePredecessor",actual.includes("canonical_step_pair_predecessor (orbit 196 (t-23)) u U\n      (DecimalDigits.orbit_positive 196 (by decide) (t-23)) huStep"));
  ck("sameEdgeOrientation",actual.includes("exact (huz j hj).symm"));
  ck("derivedWidthRoom",old[167].raw==="23 ≤ U"&&actual.includes("have hUFour : 4 ≤ U := Nat.le_trans (by decide) hRetained167"));
  ck("actualSixProfileBinding",old[172].raw==="FreeBitEarlierSevenCellProfile (columnSum u U) U a b"&&actual.includes("have hProfiles := hRetained172\n    unfold FreeBitEarlierSevenCellProfile at hProfiles"));
  const start=actual.indexOf("rcases hProfiles with hA | hB | hC | hD | hE | hF"),end=actual.indexOf("  have hNext :=",start),branches=actual.slice(start,end).split(/\n    · /).slice(1),heads=[[2,3],[2,3],[2,3],[6,13],[6,13],[6,18]];
  ck("allSixHeadCases",branches.length===6);
  for(let j=0;j<6;j++){const b=branches[j];ck("headCaseOrigin:"+j,b.includes(":= h"+"ABCDEF"[j]));ck("headCaseValues:"+j,b.includes("columnSum u U 0 = 5")&&b.includes("columnSum u U 1 = "+heads[j][0])&&b.includes("columnSum u U 2 = "+heads[j][1]));for(let k=0;k<3;k++)ck("physicalListProjection:"+j+":"+k,b.includes("congrArg (fun xs : List Nat => xs.getD "+k+" 0) hCoefficients"));const route=j<3?"Or.inl ⟨h1, h2⟩":j<5?"Or.inr (Or.inl ⟨h1, h2⟩)":"Or.inr (Or.inr ⟨h1, h2⟩)";ck("headCaseRoute:"+j,b.includes("exact ⟨h0, "+route+"⟩"));}
  ck("oneLiteralFull9Application",actual.split("five_leading_selected_triples_nongrowing").length-1===1&&actual.includes("five_leading_selected_triples_nongrowing\n      (columnSum z Z) (columnSum u U) Z U hzAdm hzWidth hzJoin hUFour hHead"));
  ck("completeFull9Return",actual.includes("obtain ⟨hZFour, hZU, hzNG, hTriple⟩ := hNext"));
  const donor=I.sources["P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestIncomingProfile"];
  ck("canonicalHelperCopy",id(donor).computed_git_blob==="9a4afcdee918bf435a4b7f03c88b5c27d1ff2167"&&donor.includes(api.helper_copy.body)&&actual.includes(api.helper_copy.body));
  ck("auditProfileVisible",files.actual_audit.body.includes("open P196.Actual196NongrowthAdjacency.ZeroGapFiveLeadingSelectedTripleIncoming"));
  const caller="t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne";
  ck("all18ParentArguments",actual.includes("\n      "+caller));ck("all18AuditArguments",files.actual_audit.body.includes("\n    "+caller));

  const inv=I.inverse,cp=inv.creation_pairs,dp=inv.correspondence_pairs,pairs=[...cp,...dp];
  ck("inverseCounts",cp.length===9&&dp.length===5&&pairs.length===14&&eq(inv.counts,{whole_creations:9,correspondences:5,total_pairs:14,total_stages:14,total_positions:14}));
  let stages=0;
  for(const p of pairs){let s=p.before;ck("inverseBefore:"+p.name,eq(id(s),p.before_identity));
    for(const e of p.stages){ck("forwardSpan:"+p.name,s.slice(e.offset,e.offset+e.deleted.length)===e.deleted);s=s.slice(0,e.offset)+e.inserted+s.slice(e.offset+e.deleted.length);stages++;}
    ck("forwardWhole:"+p.name,s===p.after&&eq(id(s),p.after_identity));
    for(const e of [...p.stages].reverse()){ck("reverseSpan:"+p.name,s.slice(e.offset,e.offset+e.inserted.length)===e.inserted);s=s.slice(0,e.offset)+e.deleted+s.slice(e.offset+e.inserted.length);}
    ck("reverseWhole:"+p.name,s===p.before);
  }
  ck("fourteenStages",stages===14);for(const p of cp)ck("wholeCreation:"+p.name,p.before===""&&p.after===files[p.name].body&&p.path===files[p.name].path);
  ck("callerInverseBinding",dp[0].before===parent.prefix&&dp[0].after===ad.prefix);
  ck("termInverseBinding",dp[1].before===ob[3].raw&&dp[1].after===nb[3].raw);
  for(let j=0;j<3;j++){const e=api.endpoints[j];ck("auditHeaderInverseBinding:"+e.role,dp[2+j].before===e.full_header&&dp[2+j].after===e.full_example_header);}
  ck("helperJournal",inv.helper_copy.literal===true&&inv.helper_copy.body===api.helper_copy.body);
  ck("noOldMutation",inv.old_packets_changed===false&&contract.old_packets_changed===false);
  ck("allSourceOnly",inv.native_executed===false&&contract.status==="SOURCE_ONLY_NATIVE_PENDING"&&contract.native_execution===null&&contract.runtime_admission===null&&contract.base===null);
  ck("scopeAgreement",eq(contract.scope,api.scope)&&cl.nodes===api.scope.project_source_nodes&&cl.edges===api.scope.project_source_edges);
  ck("freeBitsRetained",ad.result.includes("FreeBitEarlierSevenCellProfile (columnSum u U) U a b")&&!ad.result.includes("a = 0 ∧ b = 0"));
  const failed=checks.filter(x=>!x.passed);
  return {schema:"p196-original88-second-oldest-author-checks-v1",status:failed.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY",passed:checks.length-failed.length,total:checks.length,failed,scope:api.scope,checks,limitations:["Saved source, type, interface and inverse checks only; no Lean execution.","No new scalar enumeration or full-row realizability claim.","No provider, original archive, workflow, ref, or runtime authority action.","The original free bits remain unselected."]};
}
