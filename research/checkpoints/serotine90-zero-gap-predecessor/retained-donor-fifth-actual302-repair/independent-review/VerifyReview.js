function verifyRetainedDonorFifthRepairPeer(x){
 const U=Function(x.utility_factory)(),id=s=>U.rawIdentity(U.utf8Encode(s));
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),rows=[];
 const ok=(name,value)=>{if(!value)throw Error(name);rows.push({name,status:"PASS"});};
 for(const[k,r]of Object.entries(x.records))ok("exact complete record "+k,same(id(r.body),r.identity));
 const old=x.records.baseline.body,neu=x.records.source.body,audit=x.records.audit.body;
 const inv=JSON.parse(x.records.inverse.body),log=x.records.stdout.body;
 const process=JSON.parse(x.records.process.body),receipt=JSON.parse(x.records.receipt.body);
 ok("complete original and selected inverse bodies",inv.before===old&&inv.after===neu&&same(id(old),inv.before_identity)&&same(id(neu),inv.after_identity));
 ok("exact three insertion stages",inv.stages.length===3&&inv.changes===3);
 let current=old;
 for(const s of inv.stages){
  ok("stage prior identity "+s.row,same(id(current),s.before_identity));
  ok("only literal Nat.reduceAdd insertion "+s.row,s.old_text===""&&s.new_text==="    simp only [Nat.reduceAdd] at hl hh el eh ee\n");
  current=current.slice(0,s.offset_utf16)+s.new_text+current.slice(s.offset_utf16);
  ok("stage selected identity "+s.row,same(id(current),s.after_identity));
 }
 ok("whole forward exact",current===neu);
 for(const s of [...inv.stages].reverse()){
  ok("inverse exact inserted position "+s.row,current.slice(s.offset_utf16,s.offset_utf16+s.new_text.length)===s.new_text);
  current=current.slice(0,s.offset_utf16)+current.slice(s.offset_utf16+s.new_text.length);
 }
 ok("whole inverse exact",current===old);
 const name="theorem same_retained_donor_fifth";
 const header=t=>{const a=t.indexOf(name);return t.slice(a,t.indexOf(" := by",a));};
 ok("public full17 header and result unchanged",header(neu)===header(old));
 ok("full17 binder order retained",header(neu).includes("(T L e : Nat) (q z dy dx a : Nat → Nat) (u v w H : Nat)")&&header(neu).includes("(hL : 6 ≤ L)")&&header(neu).includes("(he : e ≤ 1) (hq4 : columnSum q L 4 = 2+9*e)")&&header(neu).includes("(hwOne : w = 1)"));
 ok("full imported audit call unchanged",audit.includes("T L e q z dy dx a u v w H hL hRows he hq4 hwOne")&&x.records.audit.identity.computed_git_blob==="42159e4d624478f44d5e22db2294abcc9f08ce53");
 ok("import options and all four private declarations literal",neu.slice(0,neu.indexOf(name))===old.slice(0,old.indexOf(name)));
 ok("remaining proof bytes literal",neu.replaceAll("    simp only [Nat.reduceAdd] at hl hh el eh ee\n","")===old);
 ok("exact144-byte proof-only addition",id(neu).bytes-id(old).bytes===144);
 for(const row of ["z","dy","dx"]){
  const block=neu.slice(neu.indexOf("  have h"+row+"Out"),neu.indexOf("  have h"+row+"Out")+1050);
  ok("normalization before quotient facts for "+row,block.indexOf("simp only [Nat.reduceAdd] at hl hh el eh ee")>=0&&block.indexOf("simp only [Nat.reduceAdd] at hl hh el eh ee")<block.indexOf("have hLowRange :="));
 }
 ok("same source existing Nat.reduceAdd availability",old.includes("simp only [Nat.reduceSub,Nat.reduceAdd,haTarget,haThree,haLowOne,haHighOne] at ga"));
 ok("no admitted or native proof shortcut",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(neu));
 const observed=[...log.matchAll(/Source35RetainedDonorFifth\.lean:(\d+):(\d+): error: omega/g)].map(m=>[+m[1],+m[2]]);
 ok("exact six observed errors at three sites",same(observed,[[160,42],[160,42],[172,42],[172,42],[184,42],[184,42]]));
 for(const r of ["z","dy","dx"])ok("actual literal carry5 countermodel "+r,log.includes("carry (columnSum "+r+" L) 5"));
 ok("actual process failed without timeout",process.status==="FAILED"&&process.returncode===1&&process.timed_out===false&&process.raw_streams_complete===true&&process.elapsed_seconds===3.81648696000002);
 ok("actual stdout belongs to failed process",process.stdout.git_blob===id(log).computed_git_blob&&process.stdout.sha256===id(log).sha256&&process.stdout.bytes===id(log).bytes);
 ok("outer failure has no replay key ledger or credit",receipt.status==="FAILED"&&receipt.kind==="compile"&&receipt.process===null&&receipt.ledger_written===false&&receipt.trace_synthesized===false&&receipt.canonical_replay_key===null&&receipt.mathematical_endpoint_credit===null);
 const imp="P196Research82/Source35OriginalRowIdentification.lean";
 ok("recorded selected820f import context retained",receipt.context_before[imp].git_blob==="820f9161294eb2400dc804a1ec668f3666795492"&&neu.startsWith("import P196Research82.Source35OriginalRowIdentification\n"));
 ok("failed source never treated as accepted",log.includes("sorryAx")&&x.native_result===null);
 return {schema:"p196-retained-donor-fifth-minimal-repair-independent-v1",status:"PASS_SOURCE_ONLY",count:rows.length,failed:0,checks:rows,selected_source:id(neu),unchanged_full17_audit:id(audit),native_result:null,provider_requests:0,python_or_lean_execution:false,ref_changes:0,infrastructure_rereview:false};
}