#@ use int.Int
#@ use mach.asm.X86

    .text
    .globl main

main: # havoc temporary removed
# @ havoc rax rbx
# @ assert rax = rbx
        ret

##         xorq    %rax, %rax
##         mov $1, %rbx
## #@ assert rax = 0
## #@ havoc rax rbx
##         mov $1, %rbx
