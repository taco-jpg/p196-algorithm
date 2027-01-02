function buildObservationCachedRepair(d,oldSource){
 const quoteView=v=>v.kind==="truncated"?"(.truncated ["+v.xs.join(",")+"])":"(.full ["+v.xs.join(",")+"] "+(v.c===null?"none":"(some "+v.c+")")+")";
 const quoteViews=xs=>"["+xs.map(quoteView).join(",")+"]";
 const cut=5,layerIndex=d.layer_sets.map(xs=>new Map(xs.map((x,i)=>[x.key,i]))),edges=[],ends=[];
 for(let i=cut;i<=18;i++){
  edges[i]=new Map();ends[i]=new Map();
  for(const row of d.rows){
   const key=row.path[i],last=layerIndex[18].get(row.path[18]);
   if(ends[i].has(key)&&ends[i].get(key)!==last)throw Error("Non-deterministic end");
   ends[i].set(key,last);
   if(i<18){const target=layerIndex[i+1].get(row.path[i+1]);if(edges[i].has(key)&&edges[i].get(key)!==target)throw Error("Non-deterministic edge");edges[i].set(key,target);}
  }
 }
 const ns="Fusion196.VerticalStack.PrebadgeMacroCorrelation",base="P196.VerticalStack.",mods=[];
 const header=imp=>"import "+base+imp+"\n\nnamespace "+ns+".PrefixCache\nopen Agent107.FoldedTransducer Agent107.FoldedDFA\n\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 20000\n\n";
 const close="\nend "+ns+".PrefixCache\n";
 const publicTypes=[];
 function layer(i){
  let out="";
  for(let j=0;j<d.layer_sets[i].length;j++){
   const state=d.layer_sets[i][j],name="s"+i+"_"+j,final=ends[i].get(state.key);
   out+="def "+name+" : List CausalView := "+quoteViews(state.views)+"\n\n";
   const stmt="runViews 2 (commonPrefix.drop "+i+") "+name+" = s18_"+final;
   publicTypes.push({name:ns+".PrefixCache."+name,type:"List CausalView"});
   publicTypes.push({name:ns+".PrefixCache."+name+"_tail",type:stmt});
   out+="theorem "+name+"_tail : "+stmt+" := by\n";
   if(i===18)out+="  rfl\n\n";
   else {
    const next=edges[i].get(state.key),p=d.prefix[i];
    out+="  have hs : runViews 2 ["+p+"] "+name+" = s"+(i+1)+"_"+next+" := by decide\n";
    out+="  change runViews 2 (["+p+"] ++ (commonPrefix.drop "+(i+1)+")) "+name+" = s18_"+final+"\n";
    out+="  rw [runViews_append, hs]\n";
    out+="  exact s"+(i+1)+"_"+next+"_tail\n\n";
   }
   if(i===18){
    out+="theorem "+name+"_covered :\n    prefixGroups_2.any (fun ys => sameViews "+name+" ys) = true := by decide\n\n";
    publicTypes.push({name:ns+".PrefixCache."+name+"_covered",type:"prefixGroups_2.any (fun ys => sameViews "+name+" ys) = true"});
   }
  }
  return out;
 }
 let source=header("PrebadgeFixedObservationPart02");for(let i=18;i>=14;i--)source+=layer(i);source+=close;
 mods.push({module:base+"PrebadgeFixedObservationCacheTerminal",source,range:[14,18]});
 source=header("PrebadgeFixedObservationCacheTerminal");for(let i=13;i>=9;i--)source+=layer(i);source+=close;
 mods.push({module:base+"PrebadgeFixedObservationCacheMiddle",source,range:[9,13]});
 source=header("PrebadgeFixedObservationCacheMiddle");for(let i=8;i>=5;i--)source+=layer(i);
 const count=d.layer_sets[5].length;
 source+="def cacheAt : Nat → List CausalView\n";
 for(let j=0;j<count;j++)source+="  | "+j+" => s5_"+j+"\n";
 source+="  | _ => []\n\n";
 source+="def suffixCovered (xs : List CausalView) : Prop :=\n  prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) xs) ys) = true\n\n";
 source+="theorem cacheAt_covered : ∀ i : Nat, suffixCovered (cacheAt i)\n";
 for(let j=0;j<count;j++){
  const final=ends[5].get(d.layer_sets[5][j].key);
  source+="  | "+j+" => by\n    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_"+j+") ys) = true\n    rw [s5_"+j+"_tail]\n    exact s18_"+final+"_covered\n";
 }
 source+="  | "+Array(count).fill("Nat.succ (").join("")+"n"+")".repeat(count)+" => by\n    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) []) ys) = true\n    decide\n\n";
 source+="def headMatches (r : CausalView × Nat) : Bool :=\n  decide (runViews 2 (commonPrefix.take 5) [r.1] = cacheAt r.2)\n\n";
 source+="theorem prefixCovered_of_headMatch (r : CausalView × Nat)\n    (h : headMatches r = true) :\n    prefixCovered prefixGroups_2 2 r.1 = true := by\n";
 source+="  have hh : runViews 2 (commonPrefix.take 5) [r.1] = cacheAt r.2 :=\n    of_decide_eq_true h\n";
 source+="  have hw : runViews 2 commonPrefix [r.1] =\n      runViews 2 (commonPrefix.drop 5) (cacheAt r.2) := by\n";
 source+="    change runViews 2 ((commonPrefix.take 5) ++ (commonPrefix.drop 5)) [r.1] =\n      runViews 2 (commonPrefix.drop 5) (cacheAt r.2)\n";
 source+="    rw [runViews_append, hh]\n";
 source+="  unfold prefixCovered\n  rw [hw]\n  exact cacheAt_covered r.2\n\n";
 source+="theorem rows_cover (rows : List (CausalView × Nat))\n    (h : rows.all headMatches = true) :\n    (rows.map Prod.fst).all (prefixCovered prefixGroups_2 2) = true := by\n";
 source+="  apply List.all_eq_true.mpr\n  intro v hv\n  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv\n  exact prefixCovered_of_headMatch r ((List.all_eq_true.mp h) r hr)\n";
 source+="\n#print axioms cacheAt_covered\n#print axioms prefixCovered_of_headMatch\n#print axioms rows_cover\n";
 source+=close;mods.push({module:base+"PrebadgeFixedObservationCacheStart",source,range:[5,8]});
 const span={before:'import P196.VerticalStack.PrebadgeFixedObservationPart02',after:'import P196.VerticalStack.PrebadgeFixedObservationCacheStart'};
 let repaired=oldSource.replace(span.before,span.after);
 const opener="open Agent107.FoldedTransducer Agent107.FoldedDFA\n";
 repaired=repaired.replace(opener,opener+"open PrefixCache\n\nset_option Elab.async false\n");
 const spans=[span,{before:opener,after:opener+"open PrefixCache\n\nset_option Elab.async false\n"}];
 for(const chunk of d.chunks){
  const idx=chunk.index,old="private theorem prefix_check_2_"+idx+" :\n    inputChunk_2_"+idx+".all (prefixCovered prefixGroups_2 2) = true := by decide";
  const rows=d.rows.filter(r=>r.chunk===idx),data=rows.map(r=>"("+quoteView(r.input)+","+layerIndex[5].get(r.path[5])+")").join(",");
  const body="private def inputRows_2_"+idx+" : List (CausalView × Nat) := ["+data+"]\n\n"+
  "private theorem prefix_check_2_"+idx+" :\n    inputChunk_2_"+idx+".all (prefixCovered prefixGroups_2 2) = true := by\n"+
  "  have hm : inputRows_2_"+idx+".map Prod.fst = inputChunk_2_"+idx+" := by decide\n"+
  "  have hh := rows_cover inputRows_2_"+idx+" (by decide)\n"+
  "  simpa only [hm] using hh";
  if(repaired.split(old).length!==2)throw Error("Non-unique pending proof span "+idx);
  repaired=repaired.replace(old,body);spans.push({before:old,after:body});
 }
 const auditBefore="#check prefix_coverage_2\n",auditAfter="#check prefix_coverage_2\n#print axioms prefix_coverage_2\n";
 if(repaired.split(auditBefore).length!==2)throw Error("coverage audit anchor");
 repaired=repaired.replace(auditBefore,auditAfter);spans.push({before:auditBefore,after:auditAfter});
 mods.push({module:base+"PrebadgeFixedObservationPart03",source:repaired,range:[36,71]});
 let reverse=repaired;for(const s of [...spans].reverse()){if(reverse.split(s.after).length!==2)throw Error("Non-unique reverse repair span");reverse=reverse.replace(s.after,s.before);}
 if(reverse!==oldSource)throw Error("Repair lost old source text");
 return{schema:"ROOT361_OBSERVATION_PHASE_CACHED_LEAN_REPAIR_DRAFT_V1",status:"UNCOMPILED_PENDING_DISTINCT_PEER",cut,modules:mods,exact_repaired_source_spans:spans,intermediate_node_count:d.layer_sets.slice(5).reduce((n,x)=>n+x.length,0),original_pending_inputs:d.pending_inputs,public_cache_types:publicTypes,old_failed_source_consumed:true,accepted_parts_01_02_recompiled:false,qualification:"Ordinary decide proves only literal single-port transitions and five-port input rows. Shared imported runViews_append composes exact tail equalities. Original Part03 public coverage statement and all original input chunks remain literal."};
}
