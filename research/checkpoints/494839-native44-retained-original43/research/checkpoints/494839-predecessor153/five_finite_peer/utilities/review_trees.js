function reviewNegativeTrees(data,inventory,H) {
 const ck={},C=(k,v,d)=>{if(!v)throw Error(k+":"+JSON.stringify(d));ck[k]=(ck[k]||0)+1;};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
 function parseTree(s){
  let i=0,n=0;const skip=()=>{while(i<s.length&&/\s/.test(s[i]))i++;},key=q=>q.reduce((a,x)=>19n*a+BigInt(x),0n);
  function go(){skip();if(s.startsWith(".empty",i)){i+=6;return{rows:[],size:0,min:null,max:null};}
   C("node_token",s.startsWith("(.node",i),i);i+=6;const l=go();skip();C("row_token",s[i]==="[",i);const end=s.indexOf("]",i);C("row_end",end>=i,i);const q=JSON.parse(s.slice(i,end+1));i=end+1;C("row_nat_bounds",Array.isArray(q)&&q.every(x=>Number.isInteger(x)&&0<=x&&x<=18),q);const r=go();skip();C("close_token",s[i]===")",i);i++;n++;const k=key(q);
   C("strict_left_key",l.max===null||l.max<k);C("strict_right_key",r.min===null||k<r.min);C("exact_median_balance",l.size===Math.floor((l.size+r.size+1)/2));return{rows:l.rows.concat([q],r.rows),size:l.size+r.size+1,min:l.min===null?k:l.min,max:r.max===null?k:r.max};
  }
  const a=go();skip();C("complete_tree_text",i===s.length);C("tree_size",a.size===n);return a.rows;
 }
 const records=[],ordered={};
 for(const l of data.levels){
  const tree=inventory.byName["nTree"+l.phase],at=inventory.byName["nAt"+l.phase];
  C("two_tree_declarations",!!tree&&!!at,l.phase);C("tree_type",tree.type==="def nTree"+l.phase+" : PrefixTree");
  C("at_complete_type",at.type==="def nAt"+l.phase+" : List (List Nat)");C("at_complete_body",at.body==="members nTree"+l.phase);
  const actual=parseTree(tree.body),expected=l.nodes.map(n=>n.row).sort(cmp);
  C("all_saved_rows_exact",eq(actual,expected),l.phase);C("uniform_row_depth",new Set(actual.map(q=>q.length)).size<=1,l.phase);
  C("no_duplicate_or_merged_rows",new Set(actual.map(q=>JSON.stringify(q))).size===actual.length,l.phase);
  C("only_union_import",eq(inventory.records.find(f=>f.module===tree.module).imports,["P196.W20ScalarT240.PrefixTreeUnion"]));
  ordered[l.phase]=actual;records.push({phase:l.phase,nodes:actual.length,depth:actual[0]?.length??null,tree_source:tree.source,tree_declaration:tree.full_pin,at_declaration:at.full_pin,complete_rows_pin:H.pin(JSON.stringify(actual))});
 }
 return{schema:"P196.negative123.all-tree-review.v1",status:"PASS_EXACT_SAVED_ROWS_AND_BIGINT_ORDER",checks:ck,total_checks:Object.values(ck).reduce((a,b)=>a+b,0),records,ordered,source_or_model_invocations:0};
}