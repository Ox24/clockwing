// Run an original, locally compiled module next to a disposable counter
// build. The counter sees opcodes, never elapsed time or CPU instructions.
"use strict";
const pathProbe=(function(){
  const labels="Ok Invalid Sequence Input Arithmetic Assertion Clock Late Stale Precondition Postcondition".split(" ");
  function instance(bytes){
    return new WebAssembly.Instance(new WebAssembly.Module(bytes),{}).exports;
  }
  function subject(bytes,inspect){
    const counted=inspect.meteredCopy(bytes),plain=instance(bytes),probe=instance(counted);
    function call(name,...args){
      const ticks=probe.ticks.value;
      const result=plain[name](...args);
      if(result!==probe[name](...args))throw Error("Counter build disagrees at "+name);
      return {value:result,count:(probe.ticks.value-ticks)>>>0};
    }
    function image(){
      return Array.from({length:128},(_,i)=>call("get",i).value);
    }
    function cycle(args,elapsed,input){
      const start=probe.ticks.value;
      for(let k=0;k<128;k++)if(call("put",k,input?.[k]??0).value!==0)throw Error("Input write failed");
      const writes=(probe.ticks.value-start)>>>0;
      const begin=call("begin",...args);
      if(begin.value!==0)throw Error("Unexpected busy response");
      const finish=call("finish",elapsed);
      const total=begin.count+finish.count;
      const output=image();
      const full=(probe.ticks.value-start)>>>0;
      if(writes!==128*12||full-writes-total!==128*6)throw Error("Unexpected byte transfer cost");
      return {args,elapsed,begin:begin.count,finish:finish.count,total,full,writes,
        status:finish.value,label:labels[finish.value],output};
    }
    return {call,cycle,image};
  }
  function request(name,age){
    switch(name){
      case "prime": return [[0,0,1,0,0],1];
      case "pass": return [[1,1,1,0,0],1];
      case "stale": return [[1,1,1,age,0],1];
      case "invalid":return [[1,1,0,0,0],1];
      case "sequence":return [[1,0,1,0,0],1];
      case "clock":return [[1,1,1,0,1],0];
      case "late":return [[1,1,1,0,0],4294967295];
      default:throw Error("Unknown meter experiment");
    }
  }
  function run(bytes,inspect,name){
    const machine=subject(bytes,inspect);
    const age=Number(machine.call("word",4).value);
    const seed=machine.cycle(...request("prime",age));
    const visit=machine.cycle(...request(name,age));
    return {age,seed,visit};
  }
  return {subject,request,run};
})();
if(typeof module!=="undefined")module.exports=pathProbe;
