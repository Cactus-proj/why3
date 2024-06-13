#@ use mach.asm.X86

    .text
    .globl main

main: 
    xorq %rax, %rax
    add    $-1, %rax
#@ assert rax = 1
    add   $-1, %rax
#@ assert rax = 0
    add    $0x800000000000000, %rax
#@ assert rax = int_min
    add $-1, %rax
#@ assert rax = int_max
    ret
