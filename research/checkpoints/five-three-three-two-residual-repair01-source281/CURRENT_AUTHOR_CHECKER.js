function verify281(I){
 const H=(0,eval)(I.hashHelper+"\n({fingerprint})"),R=(0,eval)(I.reader+"\nmakeTypeReader()"),rows=[];
 const add=(name,pass)=>rows.push({name,pass:!!pass});
 for(const [k,v] of Object.entries(I.bodies))add("exact whole body "+k,JSON.stringify(H.fingerprint(v.body))===JSON.stringify(v.pin)&&v.whole_readback===true);
 const old=I.bodies.original.body,cur=I.bodies.current.body,d=JSON.parse(I.bodies.delta.body),log=I.bodies.log.body;
 const names=x=>[...x.matchAll(/^(?:(?:private|protected)\s+)?(?:theorem|def|lemma)\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
 const a=names(old),b=names(cur),changed=["low011_high010_cut","low011_high101_Qnine","four_future_C_nine","same_selected_five_three_three_two_residual"];
 add("complete declaration inventory unchanged",JSON.stringify(a)===JSON.stringify(b)&&a.length===37);
 for(const n of a){const x=R.declaration(old,n),y=R.declaration(cur,n);add("unchanged complete header "+n,x.header===y.header);if(!changed.includes(n))add("unchanged other body "+n,x.body===y.body);}
 add("exact four changed declarations",a.filter(n=>R.declaration(old,n).body!==R.declaration(cur,n).body).join("|")===changed.join("|"));
 const first=/^(?:(?:private|protected)\s+)?(?:theorem|def|lemma)\s+/m;add("prefix unchanged",old.slice(0,old.search(first))===cur.slice(0,cur.search(first)));
 const query=x=>x.split("\n").filter(l=>/^#/.test(l));add("complete source query inventory unchanged",JSON.stringify(query(old))===JSON.stringify(query(cur))&&query(cur).length===2);
 add("whole literal audit retained",I.bodies.audit.pin.git_blob_sha1==="64f1e51d8216dbea3fee8ab552ad7b65c803546c"&&query(I.bodies.audit.body).length===2);
 let f=old;for(const e of [...d.groups].reverse()){add("forward preimage "+e.original_line,f.slice(e.old_start,e.old_start+e.before.length)===e.before);f=f.slice(0,e.old_start)+e.after+f.slice(e.old_start+e.before.length);}add("whole forward equality",f===cur);
 let inv=cur;for(const e of [...d.groups].reverse()){add("inverse preimage "+e.original_line,inv.slice(e.new_start,e.new_start+e.after.length)===e.after);inv=inv.slice(0,e.new_start)+e.before+inv.slice(e.new_start+e.after.length);}add("whole inverse equality",inv===old);
 const errors=[...log.matchAll(/^OneEightLow111FiveThreeThreeTwoResidualCore\.lean:(\d+):(\d+): error:/gm)].map(m=>[+m[1],+m[2]]);
 add("all four actual diagnostic positions",JSON.stringify(errors)===JSON.stringify([[162,67],[230,67],[241,67],[658,34]]));
 add("three actual closed-omega diagnostics",(log.match(/No usable constraints found/g)||[]).length===3);
 add("actual alias diagnostic retained",log.includes("U (m + 1) + 1 = 9")&&log.includes("13 + 1 = 9"));
 for(const n of changed.slice(0,3))add("only closed kernel fallback "+n,R.declaration(cur,n).body===R.declaration(old,n).body.replace("at * <;> omega","at * <;> first | omega | decide"));
 add("explicit SAME-p typed alias",cur.includes("have emission : U p+1=9 := lower.2\n        have clash : 13+1=9 := by simpa only [uThirteen] using emission"));
 add("p remains m+1",R.declaration(cur,changed[3]).body.includes("let p := m+1"));
 add("accepted278 fallback syntax reused",I.bodies.reference278.body.includes("at * <;> first | omega | decide"));
 add("no proof escape added",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(R.strip(cur)));
 return {schema:"P196_SOURCE281_REPAIR01_FOCUSED_AUTHOR_COMPARISONS_V1",rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),old_suite_executed:false};
}
