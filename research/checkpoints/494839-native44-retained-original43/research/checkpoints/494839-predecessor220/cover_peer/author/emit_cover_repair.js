function emitCoverRepair(dataSource, coverSource, H) {
  const declarations=Array.from(dataSource.matchAll(/(?:private )?def\s+(forced24_[01](?:Piece\d+|Tree))\s*:\s*PrefixTree\s*:=/g)), defs={};
  for(const d of declarations){
    const start=d.index+d[0].length, n=dataSource.slice(start).search(/\n(?:private )?def\s|\nend\s/);
    const body=dataSource.slice(start,n<0?dataSource.length:start+n).trim();
    if(body.replace(/\.node|\.empty|forced24_[01]Piece\d+|\d+|[\(\)\[\],]|\s/g,""))throw Error("unrecognized syntax");
    const ts=body.match(/\.node|\.empty|forced24_[01]Piece\d+|\d+|[\(\)\[\],]/g)||[];let k=0;
    function list(){if(ts[k++]!=="[")throw Error("list");const a=[];while(ts[k]!=="]"){a.push(Number(ts[k++]));if(ts[k]===",")k++;else if(ts[k]!=="]")throw Error("comma");}k++;return a;}
    function tree(){const t=ts[k++];if(t===".empty")return null;if(t==="("){if(ts[k++]!==".node")throw Error("node");const l=tree(),v=list(),r=tree();if(ts[k++]!==")")throw Error("close");return{l,v,r};}if(/^forced24_[01]Piece\d+$/.test(t)){if(!(t in defs))throw Error("forward reference");return defs[t];}throw Error("token");}
    defs[d[1]]=tree();if(k!==ts.length)throw Error("trailing tokens");
  }
  const root=defs.forced24_0Tree, headRows=JSON.parse(coverSource.match(/def heads24[\s\S]*?:=\s*(\[[\s\S]*?\n\])/)[1].replace(/\s/g,"")), heads=new Set(headRows.map(JSON.stringify));
  function count(t){return t?1+count(t.l)+count(t.r):0;}
  let projected=0;function check(t){if(!t)return;if(t.v.length!==15||!heads.has(JSON.stringify(t.v.slice(0,13))))throw Error("projection mismatch");projected++;check(t.l);check(t.r);}check(root);
  if(projected!==4504||count(defs.forced24_1Tree)!==1571)throw Error("tree cardinality");
  const generic=String.raw`
/-- Structural boolean validation avoids flattening the full source tree. -/
private def allValues (p : List Nat → Bool) : PrefixTreeMembership.PrefixTree → Bool
  | .empty => true
  | .node left value right => (allValues p left && p value) && allValues p right

private theorem allValues_mem (p : List Nat → Bool)
    (tree : PrefixTreeMembership.PrefixTree) :
    allValues p tree=true →
      ∀ q, q∈PrefixTreeMembership.members tree → p q=true := by
  induction tree with
  | empty =>
      intro _ q hq
      simp only [PrefixTreeMembership.members, List.not_mem_nil] at hq
  | node left value right ihLeft ihRight =>
      intro h q hq
      have hb : (allValues p left=true ∧ p value=true) ∧
          allValues p right=true := by
        simpa only [allValues, Bool.and_eq_true] using h
      have hm : q∈PrefixTreeMembership.members left ∨ q=value ∨
          q∈PrefixTreeMembership.members right := by
        simpa only [PrefixTreeMembership.members, List.mem_append,
          List.mem_singleton, or_assoc] using hq
      rcases hm with hl | he | hr
      · exact ihLeft hb.1.1 q hl
      · simpa only [he] using hb.1.2
      · exact ihRight hb.2 q hr

private theorem allValues_node (p : List Nat → Bool)
    (left : PrefixTreeMembership.PrefixTree) (value : List Nat)
    (right : PrefixTreeMembership.PrefixTree)
    (hl : allValues p left=true) (hv : p value=true)
    (hr : allValues p right=true) :
    allValues p (.node left value right)=true := by
  change ((allValues p left && p value) && allValues p right)=true
  exact Eq.mpr (Bool.and_eq_true _ _)
    ⟨Eq.mpr (Bool.and_eq_true _ _) ⟨hl, hv⟩, hr⟩

private def subtreeAt : List Bool → PrefixTreeMembership.PrefixTree →
    PrefixTreeMembership.PrefixTree
  | [], tree => tree
  | _::_, .empty => .empty
  | false::rest, .node left _ _ => subtreeAt rest left
  | true::rest, .node _ _ right => subtreeAt rest right

private def projectionB (q : List Nat) : Bool :=
  decide (q.take 13∈heads24)

`;
  const T="Terminal22Selected16Fresh.forced24_0Tree", chunks=[], sizes=[];
  const pathText=p=>"["+p.map(x=>x?"true":"false").join(",")+"]", name=p=>"projectionAt_"+(p.length?p.map(x=>x?1:0).join(""):"root");
  function emit(t,p){
    if(!t)throw Error("premature empty branch");
    if(p.length===7){
      sizes.push(count(t));
      chunks.push(`private theorem ${name(p)} :\n    allValues projectionB (subtreeAt ${pathText(p)} ${T})=true := by\n  decide +kernel\n`);
      return;
    }
    emit(t.l,[...p,false]);emit(t.r,[...p,true]);
    const left=`(subtreeAt ${pathText([...p,false])} ${T})`,right=`(subtreeAt ${pathText([...p,true])} ${T})`;
    const target=p.length?`(subtreeAt ${pathText(p)} ${T})`:T;
    chunks.push(`private theorem ${name(p)} :\n    allValues projectionB ${target}=true := by\n  change allValues projectionB (.node ${left} ${JSON.stringify(t.v)} ${right})=true\n  exact allValues_node _ _ _ _ ${name([...p,false])}\n    (by decide +kernel) ${name([...p,true])}\n`);
  }
  emit(root,[]);
  const original=`theorem source_projection_check :\n    Terminal22Selected16Fresh.forced24_0At.all\n      (fun q => decide (q.take 13∈heads24))=true := by\n  decide +kernel`;
  const replacement=`theorem source_projection_check :\n    Terminal22Selected16Fresh.forced24_0At.all\n      (fun q => decide (q.take 13∈heads24))=true := by\n  apply List.all_eq_true.mpr\n  intro q hq\n  exact allValues_mem projectionB Terminal22Selected16Fresh.forced24_0Tree\n    projectionAt_root q hq`;
  if(coverSource.split(original).length!==2)throw Error("original proof occurrence");
  let source=coverSource.replace(original,replacement);
  const marker="/-- A literal projection certificate only: it does not evaluate partialRaw. -/";
  if(source.split(marker).length!==2)throw Error("projection marker");
  source=source.replace(marker,generic+chunks.join("\n")+"\n"+marker);
  const audits=["head_counts","source_projection_check","source_prefix_mem","head_step24","packed_zero_carry24","caps_forced24_code0_head25_cover"];
  for(const a of audits){const line="#print axioms "+a+"\n";if(source.split(line).length!==2)throw Error("audit occurrence");source=source.replace(line,"");}
  const boundaries=[
    ["head_counts",generic],
    ["source_projection_check","\ntheorem source_prefix_mem"],
    ["source_prefix_mem","\n/-- The only new transition"],
    ["head_step24","\n/-- The original full packed"],
    ["packed_zero_carry24","\n/-- The source, gate"],
    ["caps_forced24_code0_head25_cover","\nend W20ScalarT240.Terminal22Selected16Forced24Code0Head25"]
  ];
  for(const [a,b] of boundaries){const at=source.indexOf(b);if(at<0)throw Error("audit boundary "+a);source=source.slice(0,at)+"\n#print axioms "+a+"\n"+source.slice(at);}
  if(/\bsorry\b|\badmit\b|\baxiom\s/.test(source))throw Error("prohibited proof placeholder");
  return{source,metadata:{source:H.pin(source),original_cover:H.pin(coverSource),accepted_data:H.pin(dataSource),tree_nodes:projected,unchanged_other_tree_nodes:1571,leaf_count:sizes.length,leaf_sizes:sizes,parent_compositions:127,new_private_declarations:260,public_statements_unchanged:true,existing_audits_in_same_order:audits,diagnosis:"OOM source location unobserved; this repair bounds the full-tree projection computation.",native_invocations:0,status:"SOURCE_EMITTED_NATIVE_PENDING"}};
}