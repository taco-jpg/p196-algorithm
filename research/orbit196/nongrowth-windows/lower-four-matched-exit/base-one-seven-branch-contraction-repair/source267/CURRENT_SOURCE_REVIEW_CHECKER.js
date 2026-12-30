function review267repair(i,H){
 const checks=[];function ck(id,v,detail=null){checks.push({id,pass:!!v,detail});}
 const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1;
 for(const k of ["original","candidate","audit","delta","prior_peer"])ck("whole_"+k,pinEq(H.fingerprint(i[k].raw),i[k].pin));
 const old=i.original.raw,cur=i.candidate.raw,d=JSON.parse(i.delta.raw),prior=JSON.parse(i.prior_peer.raw),ed=d.edits[0];
 ck("one_edit_group",d.edits.length===1&&ed.occurrences===1);
 ck("original_pin",pinEq(d.original,i.original.pin));ck("current_pin",pinEq(d.candidate,i.candidate.pin));ck("audit_pin",pinEq(d.audit,i.audit.pin));
 const count=(s,t)=>s.split(t).length-1;
 ck("before_unique",count(old,ed.before)===1);ck("after_unique",count(cur,ed.after)===1);
 ck("whole_forward",old.replace(ed.before,ed.after)===cur);ck("whole_inverse",cur.replace(ed.after,ed.before)===old);
 ck("only_lint_normalization",ed.before==="          simpa only [bSame,qSixteen] using (show (16:Nat)%5=1 by decide)"&&ed.after==="          simp only [bSame,qSixteen,Nat.reduceMod]");
 ck("size_delta",i.candidate.pin.bytes-i.original.pin.bytes===-23);
 ck("exact_original_line444",old.split("\n")[443]===ed.before);ck("exact_current_line444",cur.split("\n")[443]===ed.after);
 function declarations(s){const ms=[...s.matchAll(/^(private )?(theorem|def|structure|lemma) ([A-Za-z0-9_]+)/gm)];return ms.map((m,j)=>{const raw=s.slice(m.index,j+1<ms.length?ms[j+1].index:s.length),z=raw.indexOf(":=");return{name:m[3],private:!!m[1],raw,header:z<0?raw:raw.slice(0,z)};});}
 const a=declarations(old),b=declarations(cur),pname="same_selected_base_one_seven_branch_contraction";
 ck("declaration_names",a.length===26&&JSON.stringify(a.map(x=>x.name))===JSON.stringify(b.map(x=>x.name)));
 for(let j=0;j<a.length;j++)ck("header_"+a[j].name,a[j].header===b[j].header);
 const other=a.filter(x=>x.name!==pname);
 ck("other25_declarations_exact",other.length===25&&other.every(x=>b.find(y=>y.name===x.name)?.raw===x.raw));
 const ah=a.find(x=>x.name===pname).header,bh=b.find(x=>x.name===pname).header;
 ck("public_header_exact",ah===bh);
 function binderNames(h){let s=h.slice(h.indexOf("\n")),p=0,out=[];while(p<s.length){while(/\s/.test(s[p]||"")&&p<s.length)p++;if(s[p]!=="(")break;let start=++p,depth=1;while(p<s.length&&depth){if(s[p]==="(")depth++;if(s[p]===")")depth--;p++;}const body=s.slice(start,p-1),colon=body.indexOf(":");if(colon<0)throw Error("binder colon");out.push(...body.slice(0,colon).trim().split(/\s+/));}return out;}
 const pn=binderNames(bh),ad=declarations(i.audit.raw);const an=binderNames(ad[0].header);
 ck("source22",pn.length===22);ck("literal22",an.length===22);ck("literal_positional_binders",JSON.stringify(pn)===JSON.stringify(an));
 ck("literal_application",i.audit.raw.includes("  exact "+pname+" "+pn.join(" ")+"\n"));
 ck("two_source_queries",JSON.stringify(cur.split("\n").filter(x=>/^#/.test(x)))===JSON.stringify(["#check "+pname,"#print axioms "+pname]));
 ck("two_audit_queries",JSON.stringify(i.audit.raw.split("\n").filter(x=>/^#/.test(x)))===JSON.stringify(["#check "+pname+"_literal","#print axioms "+pname+"_literal"]));
 ck("three_imports_unchanged",JSON.stringify(old.split("\n").filter(x=>/^import /.test(x)))===JSON.stringify(cur.split("\n").filter(x=>/^import /.test(x)))&&cur.split("\n").filter(x=>/^import /.test(x)).length===3);
 ck("preamble_unchanged",old.slice(0,old.indexOf("private theorem"))===cur.slice(0,cur.indexOf("private theorem")));
 ck("same_linter_options",JSON.stringify(old.split("\n").filter(x=>/^set_option /.test(x)))===JSON.stringify(cur.split("\n").filter(x=>/^set_option /.test(x))));
 ck("bSame_available",cur.includes("have bSame : B k=Q k :="));
 ck("qSixteen_in_scope",cur.includes("have reflected : Q k=16 → e=1 → f=0 := by\n        intro qSixteen eOne\n        have modOne : B k%5=1 := by\n"+ed.after));
 ck("same_downstream_modOne_use",cur.includes("exact residue_one_reflected_zero (B k%5) e f modOne eOne fBit exactSmall"));
 ck("existing_reduceMod_available",old.split("Nat.reduceMod").length>2);
 ck("closed_modulo",16%5===1);
 ck("no_new_proof_bypass",!ed.after.includes("sorry")&&!ed.after.includes("admit")&&!ed.after.includes("axiom")&&!ed.after.includes("native_decide")&&!ed.after.includes("set_option"));
 ck("prior_source_pin",pinEq(prior.source,i.original.pin));ck("prior_full_audit_pin",pinEq(prior.full_literal_audit,i.audit.pin));
 ck("prior156_18_retained",prior.current_comparisons.total===156&&prior.current_comparisons.assessments===18&&prior.public_inputs===22&&prior.literal_inputs===22);
 ck("exact_original_run_tuple",d.original_run===52726960678&&d.original_job===163186564329&&d.original_head==="46db8875e737ff0bed11c41a5e913dadf72fa6b4");
 return{schema:"p196-independent-source267repair01-current-evidence-v1",count:checks.length,failed:checks.filter(x=>!x.pass),checks,unchanged_headers:26,other_whole_declarations:25,public_inputs:22,full_literal_inputs:22,source_queries:2,audit_queries:2,prior_source_suite_rerun:false,native:0,provider:0,ref_write:0};
}
