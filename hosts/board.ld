/* Closed test image for an emulator. This is not a vector table or a
   bootable MCU application. Arguments, stack and return PC are supplied
   by the harness. No startup code, device registers or heap. */
ENTRY(batch)
MEMORY {
  FLASH (rx) : ORIGIN = 0x08000000, LENGTH = 128K
}
SECTIONS {
  .text : ALIGN(4) { KEEP(*(.text.batch)) *(.text .text.*) } > FLASH
  .rodata : ALIGN(8) { *(.rodata .rodata.*) } > FLASH
  .writable : ALIGN(8) { *(.data .data.* .bss .bss.* COMMON) } > FLASH
  /DISCARD/ : { *(.ARM.exidx*) *(.ARM.extab*) }
}
ASSERT(SIZEOF(.writable) == 0, "test image unexpectedly requires initialized RAM")
