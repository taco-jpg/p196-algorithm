function checkPositiveEvenZero(source,driver,model,evenSource,originalSource) {
 const rows=[],ck=(name,pass)=>{rows.push({name,pass:!!pass});if(!pass)throw Error(name);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 let tested=0,active=0;for(let g=0;g<2;g++)for(let l=0;l<2;l++)for(let h=0;h<2;h++)for(let d=0;d<10;d++)for(let v=0;v<19;v++){
  const s={overflow:g,low:l,high:h,delay:g?d:-1,started:true},ex=model.extra(s,v);
  if(model.terminal(s,v)&&ex.length===1&&ex[0]===0){active++;if(!(g===1&&l===0&&d===0&&((h===0&&v===0)||(h===1&&v===10))))throw Error("extra_terminal_counterexample");}tested++;
 }
 ck("all1520_new_terminal_cases",tested===1520&&active===2);
 const ports=[{overflow:0,low:0,high:0,delay:-1,started:true},{overflow:0,low:1,high:1,delay:-1,started:true},{overflow:1,low:0,high:0,delay:0,started:true},{overflow:1,low:0,high:1,delay:0,started:true}];
 let words=0;for(let a=1;a<=18;a++)for(let k=0;k<4;k++){
  const target={pairs:[a].concat(Array(k+1).fill(0)),center:null},actual=model.predecessors(target,50000).parents.map(model.key).sort(),predicted=new Set();
  for(let g=0;g<2;g++)for(let q=1;q<19;q++)for(let b=0;b<2;b++){
   const s=model.init(g);if(!model.trans(s,q,b)||model.emit(s,q,b)!==a)continue;const t=model.next(s,q,b);
   if(same(t,ports[0]))predicted.add(model.key({pairs:[q].concat(Array(k+1).fill(0)),center:null}));
   if(same(t,ports[1]))predicted.add(model.key({pairs:[q].concat(Array(k+1).fill(9)),center:null}));
   if(same(t,ports[2]))predicted.add(model.key({pairs:[q].concat(Array(k).fill(0)),center:0}));
   if(k===0&&same(t,ports[3]))predicted.add(model.key({pairs:[q],center:10}));
  }
  ck("complete_small_cap_inverse:"+a+":"+k,same(actual,[...predicted].sort()));words+=actual.length;
 }
 const p={pairs:[9],center:10};ck("center_ten_example",model.ready(p)&&model.key(model.step(p))===model.key({pairs:[10,0],center:null}));
 const names=[...source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]);ck("three_public_types",names.length===3);
 for(const n of names){ck("inline:"+n,source.includes("#print axioms "+n));ck("imported_full_type:"+n,driver.includes("def api_"+n+" :"));ck("imported_audit:"+n,driver.includes("#print axioms api_"+n));}
 ck("fresh_parent_exact_public_import",source.startsWith("import P196.OriginalCountObserver.EvenZeroStockInverse\n"));
 ck("uses_parent_ge_two_without_reproof",source.includes("have h := even_zero_inverse_grammar cap hcap k p")&&!source.includes("private theorem even_zero_tail"));
 ck("reuses_existing_tail_proof",source.includes("use_even_zero_stock even_zero_tail")&&evenSource.includes("private theorem even_zero_tail"));
 ck("exact_old_eta_binder",originalSource.includes("private theorem word_eta {w : Word}")&&source.includes("word_eta (w := p)"));
 ck("explicit_single_zero_exception",source.includes("k = 0 ∧ PairPath (initial 1) front cap centerTenPort")&&source.includes("p = ⟨front,some 10⟩"));
 ck("no_prohibited_construct",!new RegExp("\\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\\b").test(source));
 return{schema:"P196_POSITIVE_EVEN_ZERO_AUTHOR_CHECKS_V1",checks:rows.length,failures:0,new_terminal_cases:tested,active_terminal_cases:active,complete_small_targets:72,actual_small_predecessors:words,rows,native_entries:0};
}
