function staticTwoHeld(helper, baseline, controller, H) {
  const checks=[],C=(ok,label)=>{checks.push({label,passed:!!ok});if(!ok)throw Error(label);};
  C(controller.split(baseline).length-1===1,"baseline helper appears exactly once");
  C(helper.match(/^def /gm).length===1,"one top-level replacement helper");
  C(!helper.includes("\t"),"spaces-only indentation");
  C(helper.endsWith("\n\n\n"),"helper trailing separator");
  const definitions=t=>{
    const a=[...t.matchAll(/^def ([A-Za-z_]\w*)\(/gm)], out={};
    for(let i=0;i<a.length;i++)out[a[i][1]]=t.slice(a[i].index,i+1<a.length?a[i+1].index:t.length);
    return out;
  };
  const before=definitions(controller), after=definitions(controller.replace(baseline,helper));
  C(JSON.stringify(Object.keys(before))===JSON.stringify(Object.keys(after)),"baseline declaration order");
  for(const name of Object.keys(before)) if(name!=="validate_zero_entry_evidence") C(before[name]===after[name],"literal baseline "+name);
  const names=["read_original_zero_entry_authority","assert_continuation_paths_absent","revalidate_continuation_before_process","reserve_original"];
  const processHelpers=names.map(name=>({name,identity:H.id(before[name]),full_text:before[name]}));
  const policyMatch=helper.match(/    expected_policy = json\.loads\(r'''([^\n]*)'''\)/);
  C(!!policyMatch,"exact embedded JSON policy");
  JSON.parse(policyMatch[1]);
  const outline=helper.replace(policyMatch[0],"    expected_policy = {}");
  let quote="",escaping=false,comment=false,stack=[],line=1,closed=0;
  for(let i=0;i<outline.length;i++){
    const c=outline[i];
    if(c==="\n"){line++;comment=false;}
    if(comment)continue;
    if(quote){if(escaping){escaping=false;continue;}if(c==="\\"){escaping=true;continue;}if(c===quote)quote="";continue;}
    if(c==="#"){comment=true;continue;}
    if(c==="'"||c==='"'){quote=c;continue;}
    if("([{".includes(c))stack.push({c,line});
    if(")]}".includes(c)){const x=stack.pop();if(!x||"([{".indexOf(x.c)!==")]}".indexOf(c))throw Error("delimiter at "+line);closed++;}
  }
  C(!quote&&!stack.length,"lexically balanced strings and delimiters");
  const keys=(text,start)=>{
    let depth=0,q="",esc=false,result=[];
    for(let i=start;i<text.length;i++){
      const c=text[i];
      if(q){if(esc){esc=false;continue;}if(c==="\\"){esc=true;continue;}if(c===q)q="";continue;}
      if(c==='"'||c==="'"){
        if(depth===1){let j=i+1;for(;j<text.length;j++){if(text[j]==="\\"){j++;continue;}if(text[j]===c)break;}
          if(/^\s*:/.test(text.slice(j+1)))result.push(text.slice(i+1,j));}
        q=c;continue;
      }
      if(c==="{")depth++;if(c==="}"&&--depth===0)break;
    }
    return result;
  };
  const bk=keys(baseline,baseline.indexOf('{\n        "schema":',baseline.indexOf("validated = {")));
  const nk=keys(helper,helper.indexOf('{\n            "schema":',helper.indexOf('validated[source["git_blob"]]')));
  C(bk.length===25&&nk.length===25,"exact 25 authority fields");
  C(JSON.stringify(bk)===JSON.stringify(nk),"literal 25-field names/order");
  C(!/\b(?:undefined|NaN|console\.|JSON\.parse|await)\b/.test(helper),"no accidental JavaScript token");
  return {passed:true,comparisons:checks.length,checks,lexical_delimiters:closed,processHelpers,returnKeys:nk,baseline_nonhelper_declarations:Object.keys(before).length-1,qualification:"Pure JavaScript lexical/structure checks and exact byte comparisons, not Python execution or a Python grammar parser.",python_execution:false};
}

