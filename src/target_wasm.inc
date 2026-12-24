// Single-threaded Wasm only. No imports, callbacks or shared memory.
// The guest owns the buffers. Transfer bytes through checked indices.
#[cfg(target_arch="wasm32")]
mod abi {
    use super::*;
    use core::ptr::addr_of_mut;
    #[panic_handler]
    fn halt(_: &core::panic::PanicInfo) -> ! {core::arch::wasm32::unreachable()}
    static mut INPUT:Image=[0;128];
    static mut OUTPUT:Image=TASK.fallback;
    static mut VM:Machine=Machine::new(&TASK);
    static mut PENDING:Option<Pending<'static>>=None;
    // Inspection only. These are the words used for the compile-time expansion.
    #[no_mangle]
    pub extern "C" fn word(i:u32)->i64 {
        WORDS.get(i as usize).map(|&x|x as i64).unwrap_or(-1)
    }
    #[no_mangle]
    pub extern "C" fn put(i:u32,n:u32)->i32 {
        if i>=128 || n>255 {return -1}
        unsafe {INPUT[i as usize]=n as u8;}
        0
    }
    #[no_mangle]
    pub extern "C" fn get(i:u32)->i32 {
        if i>=128 {return -1}
        unsafe {OUTPUT[i as usize] as i32}
    }
    #[no_mangle]
    pub extern "C" fn begin(expected:u32,sequence:u32,valid:u32,age:u32,start:u32)->i32 {
        // Only a completed finish can release the mutable VM borrow.
        unsafe {
            let slot=&mut *addr_of_mut!(PENDING);
            if slot.is_some(){return -1}
            let input=INPUT;
            let vm=&mut *addr_of_mut!(VM);
            *slot=Some(vm.prepare(&TASK,&input,Stamp{expected,sequence,invalid:valid!=1,age,start}));
        }
        0
    }
    #[no_mangle]
    pub extern "C" fn finish(elapsed:u32)->i32 {
        unsafe {
            let Some(pending)=(&mut *addr_of_mut!(PENDING)).take() else {return -1};
            let result=pending.finish(elapsed);
            OUTPUT=*result.output;
            result.fault as i32
        }
    }
}
