function reviewRepairGuards(i,H){
 const guards=JSON.parse(i.guardInventory),old=i.base_runner,current=i.runner,checks=[];
 const C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 function body(s,name){const p=s.indexOf("def "+name+"(");if(p<0)throw Error("missing "+name);const tail=s.slice(p),m=/\n(?=def |if __name__)/.exec(tail);return tail.slice(0,m?m.index:tail.length).trim();}
 function calls(s){const out=[];let p=0;while((p=s.indexOf("require(",p))>=0){let j=p+8,depth=1,quote=null,escape=false;for(;j<s.length&&depth;j++){const ch=s[j];if(quote){if(escape)escape=false;else if(ch==="\\")escape=true;else if(ch===quote)quote=null;}else if(ch==='"'||ch==="'")quote=ch;else if(ch==="(")depth++;else if(ch===")")depth--;}if(depth)throw Error("unbalanced require");out.push(s.slice(p,j));p=j;}return out;}
 const oldStatus='prior["selected_target_status"] == "UNENTERED_COMPLETE29_COMPOSITION_NATIVE_PENDING"',newStatus='prior["selected_target_status"] == "UNENTERED_COMPLETE29_PROOF_REPAIR01_NATIVE_PENDING"';
 for(const g of guards){const a=body(current,g.name),b=body(old,g.name);C(g.name+" whole operative body",a===g.body.trim());C(g.name+" all require calls",H.canon(calls(a))===H.canon(g.calls.map(x=>x.exact_call)));C(g.name+" exact permitted difference",g.name==="validate_activation"?b.replace(oldStatus,newStatus)===a:b===a);}
 C("All88 operative require sites retained",guards.reduce((n,g)=>n+g.calls.length,0)===88);
 const d=JSON.parse(i.delta),change=d.executable.runner.groups[4],fresh=change.after;
 C("Failed export branch uniquely bound",current.split(fresh).length===2);
 C("Failed component never exported as accepted",fresh.includes('need(component["accepted"] is False)')&&fresh.endsWith('                continue\n            component = components[index]\n'));
 C("Only completed unique leaf stages",fresh.includes('need(len(stages) <= 1)')&&fresh.includes('stage["role"] == "leaf" and stage["kind"] == kind')&&fresh.includes('stage["terminal_observed_unix_ns"] > 0'));
 C("Failed log exact path and pin",fresh.includes('need(stage["log"]["path"] == path)')&&fresh.includes('raw, mode = read_fixed(("logs", label + ".log"))')&&fresh.includes('got = check_pin(raw, mode, stage["log"])'));
 C("Failed log credential and size guards",fresh.includes('reject_credentials(raw)')&&fresh.includes('need(total_raw <= MAX_BUNDLE)'));
 C("No failed object export",!fresh.includes('.olean')&&!fresh.includes('admitted_leaf_object')&&!fresh.includes('objects'));
 const receipt=i.failedReceipt,log=i.failedLog,pin=H.fingerprint(log),st=receipt.stages.filter(x=>x.label==="01_Actual196FiveNineEightEarlierHeadRefinementCore_compile");
 C("Actual original failed component eligible",receipt.accepted_modules.length===0&&receipt.component_verified_prefix.length===0&&receipt.modules.length===1&&receipt.modules[0].accepted===false&&st.length===1);
 C("Actual original failed log identity",st[0].role==="leaf"&&st[0].kind==="compile"&&st[0].status==="FAILED_ACTUAL_STAGE"&&st[0].terminal_observed_unix_ns>0&&st[0].log.bytes===pin.bytes&&st[0].log.sha256===pin.sha256);
 C("Original failed export includes no replay or audit log",receipt.stages.filter(x=>x.role==="leaf").length===1);
 return {status:"PASS_ALL_GUARDS_AND_BOUNDED_FAILED_LOG_EXPORT",checks,comparison_count:checks.length};
}