function review(F,H) {
  const checks=[];
  function need(id,condition,detail){checks.push({id,passed:!!condition,detail});}
  const norm=s=>s.replace(/\s+/g,"");
  const source=F.core_source,audit=F.core_audit,thin=F.late_source,ta=F.late_audit;
  const p=JSON.parse(F.core_plan),lp=JSON.parse(F.late_plan),parent=JSON.parse(F.parent136),oldLate=JSON.parse(F.late8_plan);
  const binds=JSON.parse(F.bindings),peer=JSON.parse(F.bounded_peer);
  for(const row of F.catalog){const b=F[row.key],actual=H.pin(b);need("input:"+row.key,JSON.stringify(actual)===JSON.stringify(row.pin),actual);}
  const ids=Object.keys(parent.providers);
  need("accepted-provider-count",ids.length===136&&Object.keys(p.providers).length===136,ids.length);
  for(const m of ids)need("literal-provider:"+m,JSON.stringify(p.providers[m])===JSON.stringify(parent.providers[m]),"Whole record, including historical qualification");
  for(const m of Object.keys(oldLate.providers))need("late-subset:"+m,JSON.stringify(oldLate.providers[m])===JSON.stringify(p.providers[m]),"Whole row equality");
  for(const [label,plan,expected] of [["core",p,[136,0,1,137,208]],["late",lp,[136,2,1,139,211]]]){
    need(label+":counts",JSON.stringify([plan.accepted_provider_count,plan.pending_provider_count,plan.target_count,plan.node_count,plan.project_import_edges])===JSON.stringify(expected),expected);
    const rows={...plan.providers};
    for(const r of [...plan.pending_providers,...plan.targets])rows[r.module]=r;
    const visited=new Set(),active=new Set(),order=[];
    function visit(n){
      if(visited.has(n))return;
      need(label+":graph-node:"+n,!!rows[n],"Bound complete row");
      if(!rows[n])return;
      if(active.has(n)){need(label+":cycle",false,n);return;}
      active.add(n);
      const imports=rows[n].imports.filter(s=>s.startsWith("P196."));
      need(label+":edges:"+n,JSON.stringify(imports)===JSON.stringify(plan.graph[n]),imports);
      for(const d of imports)visit(d);
      active.delete(n);visited.add(n);order.push(n);
    }
    for(const r of plan.targets)visit(r.module);
    need(label+":minimal-reachability",visited.size===expected[3]&&visited.size===Object.keys(rows).length,{visited:visited.size,rows:Object.keys(rows).length});
    need(label+":topological-order",JSON.stringify(order)===JSON.stringify(plan.topological_order),"Dependencies precede consumers");
    need(label+":no-native",plan.native_actions===0&&plan.accepted_provider_replays===0&&plan.object_acquisitions===0,"Source-only metadata");
  }
  need("core-source-pin",JSON.stringify(H.pin(source))===JSON.stringify(p.targets[0].source),H.pin(source));
  need("core-audit-pin",JSON.stringify(H.pin(audit))===JSON.stringify(p.targets[0].audit),H.pin(audit));
  need("late-source-pin",JSON.stringify(H.pin(thin))===JSON.stringify(lp.targets[0].source),H.pin(thin));
  need("late-audit-pin",JSON.stringify(H.pin(ta))===JSON.stringify(lp.targets[0].audit),H.pin(ta));
  need("public-counts",(source.match(/^theorem /gm)||[]).length===1&&(source.match(/^def /gm)||[]).length===1&&(thin.match(/^theorem /gm)||[]).length===1&&(thin.match(/^def /gm)||[]).length===0,"Core full1/one predicate; optional thin full1/no new predicate");
  const body=source.split("    (R a b c r k : Nat) : Prop :=\n")[1].split("\n\n/--")[0].trim();
  need("literal-predicate-body",audit.includes("("+body+") := rfl"),"Complete49-conjunct body compared literally");
  need("predicate-signature",norm(audit).includes(norm("Nat → Nat → Nat → (Nat → Nat) → (Nat → Nat) → Nat → (Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Prop")),"Complete13-argument signature");
  const coreHeader=`theorem actual_four_fourteen_fourteen_eleven_history
    (t L h : Nat) (d : Nat → Nat) (room : 6≤L) (hh : h<2)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[4,14,14,11,1+4*h]) :
    ∃ y K z R a b c r k,
      FourFourteenFourteenElevenEarlierAt t L h d y K z R a b c r k`;
  need("complete-core-header",norm(source.slice(source.indexOf("theorem actual_four_fourteen"),source.indexOf(" := by",source.indexOf("theorem actual_four_fourteen"))))===norm(coreHeader),"No additional age/fourth/bit premise");
  need("complete-core-audit-type",norm(audit).includes(norm("∀ (t L h : Nat) (d : Nat → Nat), 6≤L → h<2 → Canonical (orbit 196 t) d L → wordPrefix (columnSum d L) 5=[4,14,14,11,1+4*h] → ∃ y K z R a b c r k, FourFourteenFourteenElevenEarlierAt t L h d y K z R a b c r k")),"Full theorem type, all binders and conclusion");
  need("physical-terminal",source.includes("let k := carry q (R-5)")&&source.includes("have rev4 : SevenColumn.carry (q 4) k=r := back 4")&&source.includes("exact OverflowTail.nil ⟨k,hk,terminal⟩"),"Terminal witness is the actual fifth far cut");
  need("clock-guard",source.includes("have ageY := actual_width_five_three (t-1) K y roomK canY")&&source.includes("(t-1) K y (by omega) (by omega) canY firstY"),"Accepted277 supplier's2<=Ytime derived from SAME own width");
  need("same-history",source.includes("canZ,sameZ,widthZ,mapsZ,oneZ,sourceZ")&&source.includes("canY,sameY,widthY,mapsY,zero,sourceY"),"Canonical rows, modes and all maps occur in one returned witness");
  need("two-joint-bounds",body.includes("c+h≤1+r ∧ k+h≤1+r"),"Both neutral-nine restrictions retained");
  need("derived-widths",body.includes("5≤t ∧ 10≤L ∧ 9≤R")&&body.includes("(R=9 → r=1)"),"Conclusions, not entrance guards");
  need("late-keeps-history",thin.includes("have kept := history")&&thin.includes("⟨y,K,z,R,a,b,c,r,k,kept,aZero⟩"),"Complete old predicate is retained as one conjunct");
  need("late-clock",thin.includes("(late : 102≤t)")&&thin.includes("(t-2) R z canZ (by omega)")&&ta.includes("102≤t →"),"No early-time inference");
  need("late-two-keys",thin.includes("(avoid.1 bad).elim")&&thin.includes("(avoid.2.1 bad).elim"),"Only11,14,2 and11,14,11 exclusions used");
  need("late-pending",lp.pending_providers.length===2&&lp.pending_providers.every(r=>r.status==="SOURCE_ONLY_UNCOMPILED_PENDING_NATIVE"),"Neither source-only parent treated as accepted");
  for(const [n,s] of [["core",source],["late",thin],["audit",audit],["late-audit",ta]]){
    need(n+":no-forbidden-proof",!/\b(sorry|admit|native_decide|by_contra)\b/.test(s)&&!/^\s*(axiom|unsafe)\b/m.test(s),"No holes, custom axioms, unavailable by_contra, or native_decide");
  }
  for(const d of binds.donors){
    const s=F["donor_"+d.key],pin=H.pin(s),row=p.providers[d.module];
    need("donor:"+d.key,pin.git_blob===(row.source.git_blob||row.source.blob)&&pin.sha256===row.source.sha256&&pin.bytes===row.source.bytes,"Complete exact accepted source, metadata-only object identity");
    for(const name of [...(d.private_symbols||[]),...(d.public_symbols||[])])need("symbol:"+d.key+":"+name,new RegExp("\\b(?:theorem|def|inductive)\\s+"+name+"\\b").test(s),"Defining source contains exact declaration");
  }
  need("private-ten",source.includes("let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&source.includes("let space := `Direct196Overflow.BTenEighteenZeroNineReturn"),"Exact original module/namespace");
  need("private-nine",source.includes("let supplier := `P196.Actual196TwoFourteenPZeroAOneNineNineEleven")&&source.includes("let space := `Actual196TwoFourteenPZeroAOne"),"Exact original module/namespace");
  need("bounded-peer-scope",peer.passed===29&&peer.failed===0&&peer.status==="PASS_BOUNDED_SCALAR_API_REVIEW_SOURCE_NOT_REVIEWED","Independent bounded check is not mislabeled a whole-source peer");
  const carry=(x,c)=>Math.floor((x+c)/10),digit=(x,c)=>(x+c)%10;
  const ng=[];
  for(let h=0;h<2;h++){
    const target=[4,14,14,11,1+4*h],rows=[];
    function walk(i,lo,hi,src,ports){
      if(i===5){rows.push({source:src,ports});return;}
      for(let x=0;x<19;x++)for(let b=0;b<2;b++){
        const a=carry(x,lo);
        if(carry(x,b)===hi&&digit(x,lo)+digit(x,b)===target[i])walk(i+1,a,b,[...src,x],[...ports,{low_in:lo,far_out:hi,low_out:a,far_in:b}]);
      }
    }
    walk(0,0,0,[],[]);
    need("ng-unique-h"+h,rows.length===1&&JSON.stringify(rows[0].source)===JSON.stringify([2,7,7,5,10+2*h]),rows);
    need("ng-ports-h"+h,rows.length===1&&JSON.stringify(rows[0].ports.map(x=>x.low_out))==="[0,0,0,0,1]"&&JSON.stringify(rows[0].ports.map(x=>x.far_in))==="[0,0,0,1,1]","All ten cuts");
    ng.push({h,rows});
  }
  const growing=[],firstBad=[];
  for(let A=0;A<19;A++)for(let z=0;z<2;z++)if(carry(13,z)===1&&digit(A,1)+digit(13,z)===14)firstBad.push({A,z});
  need("first4-second14-growing-impossible",firstBad.length===0,firstBad);
  for(let h=0;h<2;h++){
    const outputs=[7,7,5,10+2*h];
    function walk(i,previous,lo,hi,src,ports){
      if(i===4){for(let k=0;k<2;k++)if(carry(previous,k)===hi)growing.push({h,source:[11,...src],a:ports[0].far_in,b:ports[1].far_in,c:ports[2].far_in,r:ports[3].far_in,k,ports});return;}
      for(let A=0;A<19;A++)for(let z=0;z<2;z++)if(carry(previous,z)===hi&&digit(A,lo)+digit(previous,z)===outputs[i])walk(i+1,A,carry(A,lo),z,[...src,A],[...ports,{low_in:lo,far_out:hi,low_out:carry(A,lo),far_in:z,emission:outputs[i]}]);
    }
    walk(0,11,1,1,[],[]);
  }
  need("raw-profile-count",growing.length===52&&growing.filter(x=>x.h===0).length===32&&growing.filter(x=>x.h===1).length===20,{total:growing.length,h0:32,h1:20});
  const tuple=x=>[x.h,x.a,x.b,x.c,x.r,x.k].join(",");
  const actual=new Set(growing.map(tuple)),expected=[];
  for(let h=0;h<2;h++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let r=0;r<2;r++)for(let k=0;k<2;k++)if(c+h<=1+r&&k+h<=1+r)expected.push([h,a,b,c,r,k].join(","));
  need("raw-converse-bit-parametrization",actual.size===52&&expected.length===52&&expected.every(s=>actual.has(s)),"All bit assignments satisfying the two inequalities are present");
  for(const row of growing){
    need("raw-row:"+tuple(row),JSON.stringify(row.source)===JSON.stringify([11,5+9*row.a,2+9*row.b,3+9*row.c,7+2*row.h+9*row.r])&&row.c+row.h<=1+row.r&&row.k+row.h<=1+row.r&&carry(row.source[4],row.k)===row.r&&JSON.stringify([1,...row.ports.map(x=>x.low_out)])===JSON.stringify([1,row.a,row.b,row.c,row.r]),"Original emissions, five low cuts, terminal carry and both inequalities");
  }
  const corners={};
  for(let R=5;R<=9;R++){
    const rows=growing.filter(row=>{
      for(let i=0;i<5;i++){const j=R-1-i;if(j>=0&&j<5&&row.source[i]!==row.source[j])return false;if(j===i&&row.source[i]%2!==0)return false;}
      return true;
    });
    corners[R]={reflection_and_center_candidates:rows.length,physical_cut_candidates:rows.filter(x=>R!==9||x.k===x.c).length};
    need("width-corner:"+R,R<9?rows.length===0:rows.length===32&&rows.every(x=>x.r===1)&&rows.filter(x=>x.k===x.c).length===16,corners[R]);
  }
  const failed=checks.filter(x=>!x.passed);
  return{schema:"p196.010011.author-source-review.v1",status:failed.length?"AUTHOR_CHECK_FAILED":"PASS_SOURCE_ONLY_NATIVE_PENDING",passed:checks.length-failed.length,failed:failed.length,checks,findings:failed,arithmetic:{nongrowing:ng,growing_profiles:growing,width_corners:corners},qualification:"Actual V8 text/metadata and bounded original-equation checks only. No Lean source, kernel, accepted-provider proof, actual-orbit table, or object was executed or recomputed.",native_actions:0,accepted_provider_replays:0,object_reads:0};
}

if(typeof module!=="undefined"){
  module.exports=review;
  if(require.main===module){
    const fs=require("node:fs"),path=require("node:path"),root=path.resolve(process.argv[2]||".");
    const catalog=JSON.parse(fs.readFileSync(path.join(root,"author_check_inputs.json"),"utf8"));
    const F={catalog};for(const row of catalog)F[row.key]=fs.readFileSync(path.join(root,row.path),"utf8");
    const H=new Function(fs.readFileSync(path.join(root,"reference/checksum_helper.js"),"utf8"))();
    const result=review(F,H);process.stdout.write(JSON.stringify(result,null,2)+"\n");process.exitCode=result.failed?1:0;
  }
}
