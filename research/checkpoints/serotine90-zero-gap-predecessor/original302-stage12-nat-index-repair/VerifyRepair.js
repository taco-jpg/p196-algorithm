function verifyOriginal302Stage12Repair(i) {
 const U=new Function(i.utility+";return P196RawDataBytes;")(),id=s=>U.rawIdentity(U.utf8Encode(s)),checks=[];
 const ok=(name,value)=>{if(!value)throw new Error(name);checks.push({name,pass:true});};
 for(const [name,r] of Object.entries(i.raw_evidence))ok("raw identity "+name,JSON.stringify(id(r.raw))===JSON.stringify(r.identity));
 const inv=i.inverse;let text=inv.before;
 ok("old source85e",id(text).computed_git_blob==="85e756170d855889076d8d7137ebfc0e48f68d35");
 ok("only three insertions",inv.stages.length===3);
 for(const [n,s]of inv.stages.entries()){
  ok("stage before "+n,JSON.stringify(id(text))===JSON.stringify(s.before_identity));
  ok("stage exact normalization "+n,s.old_text===""&&s.new_text==="    simp only [Nat.reduceAdd] at hl hh el eh ee\n");
  text=text.slice(0,s.offset_utf16)+s.new_text+text.slice(s.offset_utf16);
  ok("stage after "+n,JSON.stringify(id(text))===JSON.stringify(s.after_identity));
 }
 ok("whole repaired source",text===inv.after&&id(text).computed_git_blob==="d4b6f559cc710bdebdbb065bafc4f58d2f9e10cd");
 for(const s of [...inv.stages].reverse()){ok("reverse span "+s.row,text.slice(s.offset_utf16,s.offset_utf16+s.new_text.length)===s.new_text);text=text.slice(0,s.offset_utf16)+text.slice(s.offset_utf16+s.new_text.length);}
 ok("whole old-source inverse",text===inv.before);
 const header=i.interface.full_statement.full_header, start=inv.before.indexOf(header);
 ok("complete public header literal",start>=0&&inv.before.split(header).length===2&&inv.after.split(header).length===2);
 ok("all private declarations and import literal",inv.before.slice(0,start)===inv.after.slice(0,start));
 ok("exact17 endpoint",i.interface.full_statement.explicit_arguments===17&&i.interface.full_statement.endpoint==="P196Research82.Source35RetainedDonorFifth.same_retained_donor_fifth");
 ok("same imported audit42159",id(i.raw_evidence.audit.raw).computed_git_blob==="42159e4d624478f44d5e22db2294abcc9f08ce53");
 ok("audit complete direct application",i.raw_evidence.audit.raw.includes("    T L e q z dy dx a u v w H hL hRows he hq4 hwOne\n"));
 ok("normalization precedes each quotient extraction",["z","dy","dx"].every(r=>inv.after.includes("(by omega) h"+r+"Low4 h"+r+"High4 h"+r+"Target\n    simp only [Nat.reduceAdd] at hl hh el eh ee\n    have hLowRange")));
 ok("same source settings",inv.after.includes("set_option autoImplicit false\nset_option Elab.async false")&&!/\b(sorry|admit)\b/.test(inv.after));
 const proc=JSON.parse(i.raw_evidence.process.raw),receipt=JSON.parse(i.raw_evidence.receipt.raw);
 ok("actual failed stage",proc.name==="12-compile"&&proc.returncode===1&&proc.timed_out===false&&proc.elapsed_seconds===3.81648696000002);
 ok("actual raw streams complete",proc.raw_streams_complete===true&&proc.stream_limit_exceeded===false&&proc.cleanup_error===null);
 ok("stdout tuple joins actual process",proc.stdout.git_blob===id(i.raw_evidence.stdout.raw).computed_git_blob&&proc.stdout.bytes===id(i.raw_evidence.stdout.raw).bytes&&proc.stdout.sha256===id(i.raw_evidence.stdout.raw).sha256);
 ok("actual failed receipt exact",id(i.raw_evidence.receipt.raw).computed_git_blob==="7c1405bd2b37fa8a28c7feedcb76333ee7642206"&&receipt.status==="FAILED"&&receipt.kind==="compile"&&receipt.process===null);
 const failures=[...i.raw_evidence.stdout.raw.matchAll(/Source35RetainedDonorFifth\.lean:(\d+):42: error: omega could not prove/g)].map(x=>+x[1]);
 ok("only six reported Omega sites",JSON.stringify(failures)===JSON.stringify([160,160,172,172,184,184]));
 ok("old failure locations exact",failures.every(n=>inv.before.split("\n")[n-1].trim()==="rcases hCases with heZero | heOne <;> omega"));
 ok("failed elaboration axiom output retained",i.raw_evidence.stdout.raw.includes("sorryAx")&&i.native_acceptance===false);
 ok("unchanged selected RowID/Foundation boundary",i.interface.selected_import_source==="820f9161294eb2400dc804a1ec668f3666795492"&&i.interface.foundation==="8a865176625283648a8a20dd2411ed77670eb0a2");
 return{schema:"p196-original302-stage12-repair-checks-v1",status:"PASS_SOURCE_ONLY",count:checks.length,checks,native_execution:false,compiler_success_claim:false,provider_requests:0,ref_changes:0};
}