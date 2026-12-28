function closedSuffix(){
  let n=7436n;
  const rows=[];
  for(let clock=3;clock<9;clock++){
    let q=n,r=0n;
    const digits=[];
    while(q!==0n){const digit=q%10n;digits.push(String(digit));r=10n*r+digit;q=q/10n;}
    const next=n+r;
    rows.push({clock,input:String(n),consumed_digits:digits,reversal:String(r),next_clock:clock+1,output:String(next)});
    n=next;
  }
  return {initial_clock:3,initial_value:"7436",accepted_initial_interface:"Lychrel196.first_steps.2.2",rows,final_clock:9,final_value:String(n),claimed_greater_than_ten_pow_seven:n>10n**7n,qualification:"New six-step closed suffix evaluation only; not Lean/kernel acceptance and not an old diagnostic suite."};
}
