function checkNeutralRange(i,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim(),compact=s=>s.replace(/\s+/g,"");
 const get=(s,n)=>{const a=s.search(new RegExp("^(?:private )?(?:def|theorem) "+n+"\\b","m"));if(a<0)throw Error(n);const z=s.slice(a),b=z.slice(1).search(/\n(?:(?:private )?(?:def|theorem)\s|end\s)/);return(b<0?z:z.slice(0,b+1)).trim();},body=x=>x.slice(x.indexOf(":=")+2).trim();
 const rs=i.rankSource,as=i.actualSource,rp=JSON.parse(i.rankPlan),ap=JSON.parse(i.actualPlan),old=JSON.parse(i.oldData),data=JSON.parse(i.data),op=JSON.parse(i.oldRankPlan),oa=JSON.parse(i.oldActualPlan);
 for(const[label,s,f,a,p]of[["rank",rs,i.rankFull,i.rankImported,rp],["actual",as,i.actualFull,i.actualImported,ap]]){
  const t=p.targets[0];
  for(const[n,v,k]of[["source",s,"source"],["full",f,"audit"],["imported",a,"imported_audit"]])add(label+" exact "+n+" pin",eq(H.pin(v),t[k]));
  add(label+" literal imports",eq(s.match(/^import .+$/gm),t.imports.map(x=>"import "+x)));
  add(label+" no placeholders/native_decide/custom axioms",! /\b(sorry|admit|axiom|native_decide)\b/.test(s));
  add(label+" source/full/imported query contract",(s.match(/^#print axioms/gm)||[]).length===t.source_stage_query_contract[0]&&(f.match(/^#print axioms/gm)||[]).length===t.source_stage_query_contract[2]&&(a.match(/^#print axioms/gm)||[]).length===t.source_stage_query_contract[3]);
  add(label+" full example count",(f.match(/^example\b/gm)||[]).length===t.full_theorem_count+t.predicate_bodies);
  for(const c of t.contracts){const n=c.name.split(".").pop(),d=get(s,n),h=d.slice(0,d.indexOf(":=")).replace(new RegExp("^(?:def|theorem) "+n),"");add(label+" exact contract "+n,norm(h)===norm(c.header));if(c.kind==="definition")add(label+" exact definition "+n,norm(body(d))===norm(c.body));else add(label+" full type "+n,norm(f).includes(norm("example "+c.header)));}
  const all={...p.providers,...p.pending_providers,[t.module]:t},names=Object.keys(all);let errors=[],edges=0;
  for(const[m,r]of Object.entries(all)){const want=r.imports.filter(x=>x.startsWith("P196."));if(!eq(want,p.graph[m]))errors.push(m);for(const d of want){edges++;if(!all[d])errors.push(d);}}
  add(label+" exact project graph",!errors.length&&edges===p.project_import_edges);
  const reach=new Set();function visit(m){if(reach.has(m))return;reach.add(m);p.graph[m].forEach(visit);}visit(t.module);
  add(label+" all nodes reachable",reach.size===names.length&&reach.size===p.node_count&&reach.size===p.reachable_node_count);
  const pos=new Map(p.topological_order.map((m,j)=>[m,j]));add(label+" topological order",pos.size===names.length&&names.every(m=>pos.has(m)&&p.graph[m].every(d=>pos.get(d)<pos.get(m))));
  add(label+" uncompiled no actions",t.object===null&&p.status==="SOURCE_ONLY_UNCOMPILED"&&p.native_actions===0&&p.provider_replays===0);
 }
 add("rank27 originals3pending target31/49",rp.provider_count===27&&rp.pending_provider_count===3&&rp.node_count===31&&rp.project_import_edges===49);
 add("actual84 originals5pending target90/157",ap.provider_count===84&&ap.pending_provider_count===5&&ap.node_count===90&&ap.project_import_edges===157);
 add("rank all old original provider metadata literal",eq(rp.providers,op.providers));
 add("actual all old original provider metadata literal",eq(ap.providers,oa.providers));
 add("rank reuses exact old31 target",eq(rp.pending_providers[op.targets[0].module],op.targets[0]));
 add("actual preserves exact old four pending providers",Object.entries(oa.pending_providers).every(([m,r])=>eq(r,ap.pending_providers[m])));
 add("actual adds exact range rank",eq(ap.pending_providers[rp.targets[0].module],rp.targets[0]));
 add("no intermediate actual/nonNine/later-cell dependency",!Object.keys(ap.pending_providers).some(m=>/BNeutralSevenActualExclusion|SeventhNonNine|NineNineEighth|NineNineNinth/.test(m)));
 add("old31 source pinned",H.pin(i.oldRankSource).git_blob==="f62c1b605953d688c6d62ffcea0a328b782bca8e");
 add("old31 data pinned",H.pin(i.oldData).git_blob==="0986f7fcc94ef0672df41ecad0fffee23d585d50");
 add("new data pinned",H.pin(i.data).git_blob==="e475a95637fca5a12fe6f88fe344912a02817eb0");
 add("private accessors exact module namespace",rs.includes("let supplier := \x60P196.Direct196Overflow.BNeutralSevenBackwardCertificate")&&rs.includes("let space := \x60Direct196Overflow.BNeutralSevenBackwardCertificate")&&rs.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
 add("original certificate and checked rows directly reused",body(get(rs,"originalCertificate"))==="reuseNeutral31[certificate]"&&body(get(rs,"originalCheckedRows"))==="reuseNeutral31[checked_rows]");
 add("private original names exist",/private def certificate\b/.test(i.oldRankSource)&&/private theorem checked_rows\b/.test(i.oldRankSource)&&/private theorem filtered_complete\b/.test(i.oldRankSource));
 const transfer=get(rs,"transferred_original_row");
 add("transfer quantifies full original executable row",transfer.includes("unfold checkRow")&&transfer.includes("apply List.all_eq_true.mpr")&&transfer.includes("intro q member"));
 add("transfer uses original checkedRows_closed",compact(transfer).includes(compact("checkedRows_closed originalCheckedRows foundOriginal member")));
 add("transfer moves lookup through checked finite preservation",compact(transfer).includes(compact("lookup_all originalLookupsPreserved found")));
 add("transfer retains strict old rank inequality",compact(transfer).includes(compact("simpa only [checkBelow,foundHere,decide_eq_true_eq] using smaller")));
 add("lookup preservation is only finite tree lookup",compact(get(rs,"originalLookupsPreserved")).includes(compact("originalCertificate.All (fun w r => lookup certificate w=some r) := by decide")));
 const sig=w=>w.join(","),oldMap=new Map(old.nodes.map(r=>[sig(r.word),r])),map=new Map(data.nodes.map(r=>[sig(r.word),r]));
 add("123 complete nodes31cached92new",data.nodes.length===123&&old.nodes.length===31&&data.new_rows===92&&data.expanded_this_run===92);
 add("closed0 cycles0 mismatches",data.closed&&data.frontier.length===0&&data.cycles.length===0&&data.mismatches.length===0);
 add("all old31 cached rows unchanged",old.nodes.every(r=>eq(map.get(sig(r.word)),r)));
 add("all old31 lookup ranks preserved",old.nodes.every(r=>map.get(sig(r.word)).rank===r.rank&&map.get(sig(r.word)).key===r.key));
 const expected36=old.seeds.flatMap(w=>Array.from({length:6},(_,j)=>w.slice(0,6).concat(9+j)));
 add("all36 seeds present at rank<=3",expected36.length===36&&new Set(expected36.map(sig)).size===36&&expected36.every(w=>map.has(sig(w))&&map.get(sig(w)).rank<=3));
 add("30 remaining roots with exact rank histogram",data.rootRanks.length===30&&data.rootRanks.filter(r=>r.rank===3).length===19&&data.rootRanks.filter(r=>r.rank===2).length===1&&data.rootRanks.filter(r=>r.rank===1).length===10);
 add("117 remaining reachable25 old overlaps",data.reachable_words.length===117&&data.old_cache_overlap.length===25);
 add("all old11/16 filters coincide",data.old_eleven_filter_equivalence.length===123&&data.old_eleven_filter_equivalence.every(r=>r.same));
 const blocked=data.nodes.flatMap(r=>r.blocked);add("five exits onlyold21314",blocked.length===5&&blocked.every(w=>eq(w.slice(0,3),[2,13,14])));
 const adapter=s=>s.slice(s.indexOf(" const sub="),s.indexOf("  const norm="));
 add("remaining search original adapter byte-exact",adapter(i.generator)===adapter(i.oldGenerator));
 const methods=new Function(adapter(i.oldGenerator)+"\nreturn {fast,slow};")(),nrm=xs=>JSON.stringify(xs.map(sig).sort()),bad=new Set(old.certificate_bad.map(sig));
 let fresh=0,cached=0;
 for(let j=0;j<data.nodes.length;j++){
  const r=data.nodes[j],isOld=oldMap.has(sig(r.word)),row=get(rs,"checked_row_"+j);
  const proof=isOld?"transferred_original_row _ _ (by decide)":"by decide";
  add("row"+j+" exact selected proof form",norm(row)===norm("private theorem checked_row_"+j+" : checkRow certificate filteredPredecessors ["+r.word.join(",")+"] "+r.rank+"=true := "+proof));
  add("row"+j+" full seven-key strict edge ranks",r.word.length===7&&r.edges.every(w=>w.length===7&&map.has(sig(w))&&map.get(sig(w)).rank<r.rank));
  if(isOld){cached++;continue;}
  fresh++;const f=methods.fast(r.word),s=methods.slow(r.word),edges=[...new Map(f.filter(q=>!bad.has(sig(q.slice(0,3)))).map(q=>[sig(q),q])).values()];
  add("newrow"+j+" complete original fast/slow/filter",eq(f,r.all)&&nrm(f)===nrm(s)&&eq(edges,r.edges));
 }
 add("exactly92 fresh inverse checks31 transferred",fresh===92&&cached===31);
 function tree(rows){if(!rows.length)return".empty";const j=Math.floor(rows.length/2),r=rows[j];return"(.node "+r.key+" ["+r.word.join(",")+"] "+r.rank+" "+tree(rows.slice(0,j))+" "+tree(rows.slice(j+1))+")";}
 function prod(rows,off=0){if(!rows.length)return"True.intro";const j=Math.floor(rows.length/2);return"⟨"+prod(rows.slice(0,j),off)+",checked_row_"+(off+j)+","+prod(rows.slice(j+1),off+j+1)+"⟩";}
 add("exact123-node tree",body(get(rs,"certificate"))===tree(data.nodes));
 add("exact123-row proof product",norm(body(get(rs,"checked_rows")))===norm("by exact "+prod(data.nodes)));
 add("initial all36 checked through original checkInitial",compact(get(rs,"initial_checked")).includes(compact("neutralSevenRangeSeeds.all (checkInitial certificate 3)=true := by decide")));
 add("range path bound reuses original generic soundness",compact(get(rs,"neutral_seven_range_backward_path_bound")).includes(compact("initial_backPath_length_le checked_rows reuseNeutral31[filtered_complete] path initial")));
 add("range membership reuses old bit seed lemma",rs.includes("neutral_seven_seed_mem p a r pBit aBit rBit cap")&&rs.includes("List.mem_range.mpr (by omega)")&&rs.includes("have same : 9+(v-9)=v := by omega"));
 const actual=get(as,"actual_neutral_seven_range_impossible");
 add("same actual outer and third from exact head",actual.includes("congrArg (fun xs : List Nat => xs.getD 0 0) head")&&actual.includes("congrArg (fun xs : List Nat => xs.getD 2 0) head"));
 add("existing exact lateness supplier",actual.includes("actual_ten_nonfourteen_third_late t n d can outer thirdNotFourteen"));
 add("same full range seed membership",actual.includes("neutral_seven_range_seed_mem p a r v pBit aBit rBit cap lower upper"));
 add("same four actual seven-prefix steps",compact(actual).includes(compact("FixedZeroAbsentHeads actual_fixed_zero_head_impossible 7 (by decide) 4 t n d can (by omega) (by omega)")));
 add("same path contradiction bound3",actual.includes("BackPath FilteredEdge 4 (wordPrefix (columnSum d n) 7) z := path")&&actual.includes("neutral_seven_range_backward_path_bound member samePath"));
 return {schema:"p196-neutral-seven-range-author-checks-v1",status:"SOURCE_ONLY_UNCOMPILED",checked:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks,fresh_inverse_rows_checked:fresh,cached_inverse_rows_recomputed:0,old_rows_reused:cached,native_actions:0,provider_replays:0,qualification:"Author source/data checks only.31 old inverse rows are reused as exact saved data/proofs; only92 fresh rows are evaluated here. No Lean compiler/kernel ran."};
}